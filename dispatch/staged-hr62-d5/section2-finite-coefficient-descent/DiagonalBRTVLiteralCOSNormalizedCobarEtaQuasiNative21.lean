import HigherReconstruction.DiagonalBRTVLiteralCOSNormalizedCobarSingleGradedLengthPeelNative21
import HigherReconstruction.DiagonalBRTVLiteralCOSNormalizedCobarEtaQuasiFromPeel21

/-! The original ordinary normalized cobar unit is a quasi-isomorphism.
Use the verified native length peel in every integer degree on the same
unit, strict source, and differential. No choice of a new envelope. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open BarTriangular BarVariation BarCoderivation BarMarked
variable {k : Type} [Field k] {J : ℤ → Type} (u : Sigma J) {m : Ops k (Sigma J)}

theorem normalizedCobEta_quasi_native21 (st : StrictMinimal (susp J) u m) :
    DiagonalTower.Quasi (normalizedCobEta21 u st) :=
  normalizedCobEta_quasi_ofPeel21 u st (normalizedCobSingleGradedLengthPeelNative21 u st)

#print axioms normalizedCobEta_quasi_native21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
