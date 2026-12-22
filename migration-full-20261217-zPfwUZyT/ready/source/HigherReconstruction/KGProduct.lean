import HigherReconstruction.KGSum

/-! The bilinear product on the finite-support integer totalization. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Assemble
open DiagonalTower DiagonalWeights DiagonalDGA HHPrimitive HHBarMap HHBarMap.DGSide BarCoderivation
open scoped DirectSum
universe u v
set_option maxHeartbeats 1000000
set_option maxRecDepth 5800
set_option synthInstance.maxHeartbeats 130000
variable {k : Type u} [Field k] (A : DiagonalDGA.Algebra.{u,u} k) {i j l n : ℤ}

def left0 (i : ℤ) (x : A.c.X i) : Total A →ₗ[k] Total A :=
  fold A (fun j => (put A (i+j)).comp (A.m rfl x))

theorem left0_put (x : A.c.X i) (y : A.c.X j) :
    left0 A i x (put A j y) = put A (i+j) (A.m rfl x y) := by
  rw [left0,fold_put];rfl

def left (i : ℤ) : A.c.X i →ₗ[k] Total A →ₗ[k] Total A where
  toFun := left0 A i
  map_add' x y := by
    apply ext A
    intro j z
    rw [LinearMap.add_apply,left0_put,left0_put,left0_put,map_add,
      LinearMap.add_apply,map_add]
  map_smul' r x := by
    apply ext A
    intro j z
    rw [RingHom.id_apply,LinearMap.smul_apply,left0_put,left0_put,
      map_smul,LinearMap.smul_apply,map_smul]

def mul : Total A →ₗ[k] Total A →ₗ[k] Total A := fold A (left A)

theorem mul_put (e : i+j=n) (x : A.c.X i) (y : A.c.X j) :
    mul A (put A i x) (put A j y) = put A n (A.m e x y) := by
  subst n
  rw [mul,fold_put]
  exact left0_put A x y

def u : Total A := put A 0 A.u

theorem left_u (x : Total A) : mul A (u A) x = x := by
  induction x using pieces A with
  | z => rw [map_zero]
  | g i x => rw [u,mul_put A (zero_add i),(A.unit x).1]
  | a x y h g => rw [map_add,h,g]

theorem right_u (x : Total A) : mul A x (u A) = x := by
  induction x using pieces A with
  | z => rw [map_zero,LinearMap.zero_apply]
  | g i x => rw [u,mul_put A (add_zero i),(A.unit x).2]
  | a x y h g => rw [map_add,LinearMap.add_apply,h,g]

#print axioms mul_put
#print axioms left_u
#print axioms right_u

end HigherReconstruction.PointRecovery.Morita.Assemble
