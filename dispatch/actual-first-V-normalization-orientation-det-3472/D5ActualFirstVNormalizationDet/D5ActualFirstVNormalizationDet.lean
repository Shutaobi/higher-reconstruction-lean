import D5ActualFirstVNormalizationJet
import Mathlib.Tactic.Ring

/-! Orientation of the real retained-Ŷ normalization:
columns (dŶ,dU,dẐ), rows (dX′,dU,dY′). This identifies the
relative-volume factor in the actual raw coordinates. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
universe u v
variable (K : Type u) [Field K]
variable {R : Type v} [CommRing R]

private def firstVNormDet3 (a b c d e f g h i : R) : R :=
  a * (e * i - f * h) - b * (d * i - f * g) + c * (d * h - e * g)

def firstVActualNormalizationDet (g : OldUBase K →+* R) (y : R) : R :=
  let jY := firstVNormalizationJet K g y 1 0 0
  let jU := firstVNormalizationJet K g y 0 1 0
  let jZ := firstVNormalizationJet K g y 0 0 1
  let x := firstVActualXPrimePoly K
  let u := Polynomial.C (oldUV K)
  let z := firstVActualYPrimePoly K
  firstVNormDet3 (jY x).snd (jU x).snd (jZ x).snd
    (jY u).snd (jU u).snd (jZ u).snd
    (jY z).snd (jU z).snd (jZ z).snd

theorem firstVActualNormalizationDet_eq_one (g : OldUBase K →+* R) (y : R) :
    firstVActualNormalizationDet K g y = 1 := by
  simp [firstVActualNormalizationDet, firstVNormDet3, firstVNormJet_xPrime_dY,
    firstVNormJet_ratio, firstVNormJet_yPrime]

#print axioms firstVActualNormalizationDet_eq_one
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
