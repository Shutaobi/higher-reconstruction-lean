import HigherReconstruction.KGProduct

/-! Strict associativity on the direct sum, retaining the actual component degrees. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Assemble
open DiagonalTower DiagonalWeights DiagonalDGA HHPrimitive HHBarMap HHBarMap.DGSide BarCoderivation
open scoped DirectSum
universe u v
set_option maxHeartbeats 1000000
set_option maxRecDepth 5800
set_option synthInstance.maxHeartbeats 130000
variable {k : Type u} [Field k] (A : DiagonalDGA.Algebra.{u,u} k) {i j l n : ℤ}

theorem assoc (x y z : Total A) : mul A (mul A x y) z = mul A x (mul A y z) := by
  induction x using pieces A with
  | z => simp only [map_zero,LinearMap.zero_apply]
  | a x y h g => simp only [map_add,LinearMap.add_apply,h,g]
  | g i x =>
    induction y using pieces A with
    | z => simp only [map_zero,LinearMap.zero_apply]
    | a y y' h g => rw [map_add,map_add,LinearMap.add_apply,map_add,LinearMap.add_apply,map_add,h,g]
    | g j y =>
      induction z using pieces A with
      | z => simp only [map_zero]
      | a a b h g => rw [map_add,map_add,map_add,h,g]
      | g l z =>
        rw [mul_put A (rfl : i+j=i+j),mul_put A (rfl : i+j+l=i+j+l),
          mul_put A (rfl : j+l=j+l),mul_put A (add_assoc i j l).symm,A.assoc]

def ring : Ring (Total A) where
  __ := inferInstanceAs (AddCommGroup (Total A))
  one := u A
  mul := fun x y => mul A x y
  mul_one := right_u A
  one_mul := left_u A
  mul_assoc := assoc A
  zero_mul x := by change mul A 0 x = 0;rw [map_zero,LinearMap.zero_apply]
  mul_zero x := map_zero _
  left_distrib x y z := map_add _ y z
  right_distrib x y z := by change mul A (x+y) z = mul A x z + mul A y z;rw [map_add,LinearMap.add_apply]

attribute [local instance] ring

def alg : _root_.Algebra k (Total A) := Algebra.ofModule
  (fun r x y => by
    change mul A (r • x) y = r • mul A x y
    rw [map_smul,LinearMap.smul_apply])
  (fun r x y => map_smul (mul A x) r y)

theorem put_prod (e : i+j=n) (x : A.c.X i) (y : A.c.X j) :
    put A i x * put A j y = put A n (A.m e x y) := mul_put A e x y

#print axioms assoc
#print axioms ring
#print axioms alg

end HigherReconstruction.PointRecovery.Morita.Assemble
