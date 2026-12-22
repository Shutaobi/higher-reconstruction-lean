import HigherReconstruction.KGRing

/-! Total differential and its signed product law on an arbitrary (finite-support) second argument. -/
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

def d : Total A →ₗ[k] Total A :=
  fold A (fun i => (put A (i+1)).comp (A.c.d i))

theorem d_put (x : A.c.X i) :
    d A (put A i x) = put A (i+1) (A.c.d i x) := by
  rw [d,fold_put];rfl

theorem d_square (x : Total A) : d A (d A x) = 0 := by
  induction x using pieces A with
  | z => rw [map_zero,map_zero]
  | g i x => rw [d_put,d_put,A.c.dd,map_zero]
  | a x y h g => rw [map_add,map_add,h,g,add_zero]

theorem d_product (x : A.c.X i) (y : Total A) :
    d A (put A i x * y) = d A (put A i x) * y +
      koszulSign k i • (put A i x * d A y) := by
  induction y using pieces A with
  | z => rw [mul_zero,map_zero,mul_zero,mul_zero,smul_zero,add_zero]
  | a y z h g =>
    rw [mul_add,map_add,h,g,mul_add,map_add,mul_add,smul_add,add_add_add_comm]
  | g j y =>
    rw [put_prod A (rfl : i+j=i+j),d_put,A.leibniz,map_add,d_put,d_put,
      put_prod A (show i+1+j=i+j+1 by omega),put_prod A (show i+(j+1)=i+j+1 by omega)]
    unfold koszulSign twist
    split
    · rw [one_smul]
    · rw [map_neg,neg_one_smul]

def dg : COS.AlgebraDG k where
  T := Total A
  W := W A
  d := d A
  valid := {
    grading := grading A
    unit := ⟨A.u,rfl⟩
    product := by
      rintro i j _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
      exact ⟨_,(put_prod A rfl x y).symm⟩
    shift := by
      rintro i _ ⟨x,rfl⟩
      exact ⟨_,(d_put A x).symm⟩
    square := d_square A
    leibniz := by
      rintro i _ ⟨x,rfl⟩
      exact d_product A x }

#print axioms d_product
#print axioms dg

end HigherReconstruction.PointRecovery.Morita.Assemble
