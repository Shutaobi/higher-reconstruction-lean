import HigherReconstruction.HR42BoothActualWordRowDual
import Mathlib.LinearAlgebra.TensorProduct.Basic

/-! The actual evaluation natural map in Booth 6.4.6, on the original
eΛ and Λe, before specializing to free terms of a bar subcomplex. -/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Recognition
open PCTensor.Words
open scoped TensorProduct
universe u
variable {R G : Type u} [CommRing R] [AddCommGroup G] [Module R G]
    (k : Type u) [Field k] [Algebra k R] [Module k G] [IsScalarTower k R G]
    (E : Corner R G)
variable (V : Type u) [AddCommGroup V] [Module R V]

def boothBarTermAction :
    V ⊗[R] M R (E.data k) →ₗ[R] (N R (E.data k) →ₗ[R] V) :=
  TensorProduct.lift {
    toFun v := {
      toFun y := (boothWordRowDual k E y).smulRight v
      map_add' y z := by
        apply LinearMap.ext
        intro x
        change (boothWordRowDual k E (y + z) x) • v =
          (boothWordRowDual k E y x) • v + (boothWordRowDual k E z x) • v
        rw [map_add, LinearMap.add_apply, add_smul]
      map_smul' c y := by
        apply LinearMap.ext
        intro x
        change (boothWordRowDual k E (c • y) x) • v =
          c • ((boothWordRowDual k E y x) • v)
        rw [map_smul, LinearMap.smul_apply, smul_eq_mul, mul_smul] }
    map_add' v w := by
      apply LinearMap.ext
      intro y
      apply LinearMap.ext
      intro x
      exact smul_add (boothWordRowDual k E y x) v w
    map_smul' c v := by
      apply LinearMap.ext
      intro y
      apply LinearMap.ext
      intro x
      exact smul_comm (boothWordRowDual k E y x) c v }

theorem boothBarTermAction_tmul (v : V) (y : M R (E.data k)) (x : N R (E.data k)) :
    boothBarTermAction k E V (v ⊗ₜ[R] y) x =
      (boothWordRowDual k E y x) • v := rfl

theorem boothBarTermAction_coefficient (v : V) (y : M R (E.data k)) (x : N R (E.data k)) :
    boothBarTermAction k E V (v ⊗ₜ[R] y) x =
      (coefficient R (E.data k) (scalar_bijective k E) (boothWordRowColProduct k E y x)) • v := by
  rw [boothBarTermAction_tmul, boothWordRowColCoefficient]

variable {V}
variable {W : Type u} [AddCommGroup W] [Module R W]
    (f : V →ₗ[R] W)

theorem boothBarTermAction_natural (t : V ⊗[R] M R (E.data k)) (x : N R (E.data k)) :
    boothBarTermAction k E W
        (TensorProduct.map f (LinearMap.id : M R (E.data k) →ₗ[R] M R (E.data k)) t) x =
      f (boothBarTermAction k E V t x) := by
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | add a b ha hb =>
    simp only [map_add, LinearMap.add_apply, ha, hb]
  | tmul v y =>
    rw [TensorProduct.map_tmul, LinearMap.id_apply, boothBarTermAction_tmul,
      boothBarTermAction_tmul, map_smul]

#print axioms boothBarTermAction_tmul
#print axioms boothBarTermAction_coefficient
#print axioms boothBarTermAction_natural
end HigherReconstruction.FiniteQuotient.Recognition
end
