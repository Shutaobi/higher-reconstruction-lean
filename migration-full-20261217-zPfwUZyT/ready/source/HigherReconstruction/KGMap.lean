import HigherReconstruction.KGDiff

/-! A homogeneous dg comparison induces a strict unital map on the whole direct sum. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Assemble
open DiagonalTower DiagonalWeights DiagonalDGA HHPrimitive HHBarMap HHBarMap.DGSide BarCoderivation
open scoped DirectSum
universe u v
set_option maxHeartbeats 1000000
set_option maxRecDepth 5800
set_option synthInstance.maxHeartbeats 130000
variable {k : Type u} [Field k] (A : DiagonalDGA.Algebra.{u,u} k) {i j l n : ℤ}

attribute [local instance] ring alg

structure Sheet (P : COS.AlgebraDG k) where
  a : ∀ i, A.c.X i →ₗ[k] P.T
  grade : ∀ i x, a i x ∈ P.W i
  one : a 0 A.u = 1
  prod : ∀ {i j n} (e : i+j=n) x y, a n (A.m e x y) = a i x * a j y
  chain : ∀ i x, a (i+1) (A.c.d i x) = P.d (a i x)

namespace Sheet
variable {A} {P : COS.AlgebraDG k} (s : Sheet A P)

theorem on_product (x y : Total A) :
    fold A s.a (x*y) = fold A s.a x * fold A s.a y := by
  induction x using pieces A with
  | z => rw [zero_mul,map_zero,zero_mul]
  | a x y h g => rw [add_mul,map_add,h,g,map_add,add_mul]
  | g i x =>
    induction y using pieces A with
    | z => rw [mul_zero,map_zero,mul_zero]
    | a x y h g => rw [mul_add,map_add,h,g,map_add,mul_add]
    | g j y => rw [put_prod A rfl,fold_put,fold_put,fold_put,s.prod]

theorem on_unit : fold A s.a 1 = 1 :=
  (fold_put A s.a 0 A.u).trans s.one

def morph : Total A →ₐ[k] P.T where
  toFun := fold A s.a
  map_add' := map_add _
  map_zero' := map_zero _
  map_mul' := s.on_product
  map_one' := s.on_unit
  commutes' r := by
    rw [Algebra.algebraMap_eq_smul_one,Algebra.algebraMap_eq_smul_one,map_smul,s.on_unit]

theorem on_put (x : A.c.X i) : s.morph (put A i x) = s.a i x := fold_put A s.a i x

def arrow : StrictDG (W A) (d A) P.W P.d where
  alg := s.morph
  grade := by
    rintro i _ ⟨x,rfl⟩
    rw [s.on_put]; exact s.grade i x
  chain x := by
    induction x using pieces A with
    | z => rw [map_zero,map_zero,map_zero]
    | g i x => rw [d_put,s.on_put,s.on_put,s.chain]
    | a x y h g => rw [map_add,map_add,h,g,map_add,map_add]

#print axioms morph
#print axioms arrow
end Sheet

end HigherReconstruction.PointRecovery.Morita.Assemble
