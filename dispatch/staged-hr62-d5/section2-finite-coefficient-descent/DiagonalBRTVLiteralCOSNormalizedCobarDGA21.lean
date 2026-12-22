import HigherReconstruction.DiagonalDGA
import HigherReconstruction.DiagonalBRTVLiteralCOSNormalizedCobarGradedUnitAssoc21
import HigherReconstruction.DiagonalBRTVLiteralCOSNormalizedCobarGradedLeibniz21

/-! The original normalized cobar quotient, with its checked integral
grading and differential, as the native one-object dg algebra. This
does not supply any unit quasi-isomorphism or factorization. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
variable {k : Type} [Field k] {J : ℤ → Type} (u : Sigma J) {m : Ops k (Sigma J)}

def normalizedCobDGA21 (st : StrictMinimal (susp J) u m) : DiagonalDGA.Algebra k where
  c := normalizedCobGradedCochain21 u st
  u := normalizedCobGradedUnit21 k u
  m e := normalizedCobGradedMul21 u e
  du := normalizedCobGradedDifferential_unit21 u st
  unit x := normalizedCobGradedMul_unit21 u x
  assoc e h x y z := normalizedCobGradedMul_assoc21 u e h x y z
  leibniz e x y := normalizedCobGradedCochain_leibniz21 u st e x y

#print axioms normalizedCobDGA21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
