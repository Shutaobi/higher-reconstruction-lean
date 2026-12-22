import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.LinearAlgebra.TensorProduct.Pi

/-! True coordinatewise restriction for a finite free sheaf model.
Its module localization follows from the literal pure-tensor formula
for the specified localization ring. -/
noncomputable section

namespace HigherReconstruction.D5ActualAffine
open scoped TensorProduct

theorem actualCoordinates_isLocalizedModule
    {R D I : Type*} [CommSemiring R] [CommSemiring D] [Algebra R D]
    [Fintype I] [DecidableEq I] (S : Submonoid R) [IsLocalization S D] :
    IsLocalizedModule S (LinearMap.compLeft (Algebra.linearMap R D) I) := by
  let j : (I → R) →ₗ[R] (D ⊗[R] (I → R)) := TensorProduct.mk R D (I → R) 1
  letI : IsLocalizedModule S j :=
    IsLocalization.tensorProduct_isLocalizedModule S D
  let E : (D ⊗[R] (I → R)) ≃ₗ[R] (I → D) :=
    (TensorProduct.piScalarRight R D D I).restrictScalars R
  have eq : E.toLinearMap.comp j = LinearMap.compLeft (Algebra.linearMap R D) I := by
    apply LinearMap.ext
    intro x
    funext i
    change TensorProduct.piScalarRight R D D I ((1 : D) ⊗ₜ[R] x) i = algebraMap R D (x i)
    rw [TensorProduct.piScalarRight_apply, TensorProduct.piScalarRightHom_tmul]
    exact (Algebra.smul_def (x i) (1 : D)).trans (mul_one _)
  rw [← eq]
  exact IsLocalizedModule.of_linearEquiv S j E

#print axioms actualCoordinates_isLocalizedModule
end HigherReconstruction.D5ActualAffine
end
