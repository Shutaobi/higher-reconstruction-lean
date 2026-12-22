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
def originalLambdaHZeroEquiv : (whole (originalLambdaPC R X)).H 0 ≃ₗ[k] Λ :=
  slotZeroBoundaryQuotientEquiv
    (V := (whole (originalLambdaPC R X)).Z 0) (W := Λ)
    ((whole (originalLambdaPC R X)).Bd 0) (originalLambdaBd_zero R X)
    (originalLambdaCycleEquiv R X)

theorem originalLambdaHZeroEquiv_class (z : (whole (originalLambdaPC R X)).Z 0) :
    originalLambdaHZeroEquiv R X (Submodule.Quotient.mk z) =
      (Canonical.presentation R X).E.symm z.val :=
  slotZeroBoundaryQuotientEquiv_mk
    (V := (whole (originalLambdaPC R X)).Z 0) (W := Λ)
    ((whole (originalLambdaPC R X)).Bd 0) (originalLambdaBd_zero R X)
    (originalLambdaCycleEquiv R X) z

#print axioms originalLambdaHZeroEquiv
#print axioms originalLambdaHZeroEquiv_class
end HigherReconstruction.PCDual.GZ.Literal
end
