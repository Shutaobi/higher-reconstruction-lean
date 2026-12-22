import HigherReconstruction.HR67OriginalLambdaHZeroCycleCoordinates
import HigherReconstruction.HR67HZeroQuotientCoordinates

/-! The original Canonical.start endpoint, with its genuinely zero
degree-zero boundary submodule and the literal coefficient projection. -/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Literal
open CompletedFiltration CompletedQuotient CompletedGinzburg PCTensor
open Ordinary Unbounded Joint
open scoped Classical
universe u
variable {k R Λ : Type u} [Field k]
    [CommRing R] [Algebra k R] [Ring Λ] [Algebra k Λ] [Algebra R Λ] [IsScalarTower k R Λ]
    [IsNoetherianRing R] [IsLocalRing R] [Module.Finite R Λ]
    [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
    [FiniteDimensional k (R ⧸ IsLocalRing.maximalIdeal R)]
variable (R) (X : HAdjoin.Data k Λ)
def originalLambdaHZeroEquiv : (whole (originalLambdaPC R X)).H 0 ≃ₗ[k] Λ := by
  let Z : Type u := ↥((whole (originalLambdaPC R X)).Z 0)
  letI : AddCommGroup Z := inferInstanceAs (AddCommGroup ↥((whole (originalLambdaPC R X)).Z 0))
  letI : Module k Z := inferInstanceAs (Module k ↥((whole (originalLambdaPC R X)).Z 0))
  let P : Submodule k Z := (whole (originalLambdaPC R X)).Bd 0
  have hP : P = ⊥ := originalLambdaBd_zero R X
  let a : Z ≃ₗ[k] Λ := originalLambdaCycleEquiv R X
  let f :=
    @slotZeroBoundaryQuotientEquiv k Z Λ
      (inferInstance : Ring k) (inferInstance : AddCommGroup Z) (inferInstance : Module k Z)
      (inferInstance : AddCommGroup Λ) (inferInstance : Module k Λ) P hP a
  exact f

theorem originalLambdaHZeroEquiv_class (z : (whole (originalLambdaPC R X)).Z 0) :
    originalLambdaHZeroEquiv R X (Submodule.Quotient.mk z) =
      (Canonical.presentation R X).E.symm z.val := by
  let Z : Type u := ↥((whole (originalLambdaPC R X)).Z 0)
  letI : AddCommGroup Z := inferInstanceAs (AddCommGroup ↥((whole (originalLambdaPC R X)).Z 0))
  letI : Module k Z := inferInstanceAs (Module k ↥((whole (originalLambdaPC R X)).Z 0))
  let P : Submodule k Z := (whole (originalLambdaPC R X)).Bd 0
  have hP : P = ⊥ := originalLambdaBd_zero R X
  let a : Z ≃ₗ[k] Λ := originalLambdaCycleEquiv R X
  exact @slotZeroBoundaryQuotientEquiv_mk k Z Λ
    (inferInstance : Ring k) (inferInstance : AddCommGroup Z) (inferInstance : Module k Z)
    (inferInstance : AddCommGroup Λ) (inferInstance : Module k Λ) P hP a z

#print axioms originalLambdaHZeroEquiv
#print axioms originalLambdaHZeroEquiv_class
end HigherReconstruction.PCDual.GZ.Literal
end
