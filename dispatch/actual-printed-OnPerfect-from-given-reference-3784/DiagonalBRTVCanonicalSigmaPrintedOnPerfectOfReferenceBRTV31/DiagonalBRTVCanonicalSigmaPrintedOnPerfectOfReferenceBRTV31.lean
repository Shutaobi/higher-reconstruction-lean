import HigherReconstruction.DiagonalBRTVCanonicalSigmaPrintedLiteralSupportedBRTVRoute31
import HigherReconstruction.DiagonalBRTVCanonicalSigmaPrintedLiteralComparisonAtPoint31
import HigherReconstruction.DiagonalBRTVComparisonAtPrintedPointEligible31
import HigherReconstruction.DiagonalBRTVOnPerfectSameRoutesTransport31

/-! The original hypothesis is a dg Morita comparison between the
two reference supports. The given actual BRTV dg routes are used
separately in each chart, and the very same unmarked comparison is
transported to the canonical literal supports. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
open CategoryTheory FormalDiagonalHessian MvPowerSeries
open PointRecovery PointRecovery.Morita Axis.MatrixBar.FirstJet SYStalk.OmegaCup31
universe u v w
variable {k I I' : Type u} [Field k] [CharZero k]
  [Fintype I] [DecidableEq I] [Fintype I'] [DecidableEq I']
variable {D : Type v} {D' : Type w} [Fintype D] [Fintype D']
variable {A : Split k I D} {B : Split k I' D'}
variable {R₀ R₁ : Type u} [CommRing R₀] [CommRing R₁]
  [_root_.Algebra k R₀] [_root_.Algebra k R₁] [IsLocalRing R₀] [IsLocalRing R₁]
variable (e : R₀ ≃ₐ[k] Hyp A.potential) (e' : R₁ ≃ₐ[k] Hyp B.potential)
  (nz : A.potential ≠ 0) (nz' : B.potential ≠ 0)
  (hEquiv : (canonicalSigmaPrintedFunctor31 e nz).IsEquivalence)
  (hEquiv' : (canonicalSigmaPrintedFunctor31 e' nz').IsEquivalence)
variable (ψ : actualSYBRTVInverseDGRoute31 k A.normalized.potential R₀)
  (ψ' : actualSYBRTVInverseDGRoute31 k B.normalized.potential R₁)
variable (hψ : actualSYBRTVInverseCokerLaw31 k (Source.presentation A e)
  (Source.regular_fibre A nz) ψ)
  (hψ' : actualSYBRTVInverseCokerLaw31 k (Source.presentation B e')
    (Source.regular_fibre B nz') ψ')
set_option maxRecDepth 4700

def canonicalSigmaPrintedOnPerfectOfReferenceBRTV31
    (p : OnPerfect (actualSYReferenceSingularity31 k (R:=R₀)).supported
      (actualSYReferenceSingularity31 k (R:=R₁)).supported) :
    OnPerfect (canonicalSigmaPrintedLiteralSingularity31 e nz hEquiv).supported
      (canonicalSigmaPrintedLiteralSingularity31 e' nz' hEquiv').supported :=
  p.transportAlongSameRoutes31
    (canonicalSigmaPrintedLiteralSupportedBRTVRoute31 e nz hEquiv ψ hψ)
    (canonicalSigmaPrintedLiteralSupportedBRTVRoute31 e' nz' hEquiv' ψ' hψ')
    (canonicalSigmaPrintedLiteralComparisonAtPoint31 e nz hEquiv).eligible31
    (canonicalSigmaPrintedLiteralComparisonAtPoint31 e' nz' hEquiv').eligible31

#print axioms canonicalSigmaPrintedOnPerfectOfReferenceBRTV31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
end
