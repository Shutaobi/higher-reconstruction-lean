import D5GeoKMReciprocalFramePairUnit
import D5GeoKMUniversalOriginalWholeRawUSixthPu
import HROriginalKMRawGraphPrincipalOpens
import D5GeoKMUniversalOriginalVArbitraryFrameLocalizedRead

/-! Specialization of the reciprocal-pair unit criterion to both
literal whole raw u-frames. The first member is their actual original
pair mark, after the exact local comparison at P_u. This never elects
to invert V: the other member is only g's original alternate mark. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth

open UniversalResidual RawProjectiveMixedSwitch HROriginalKMRawGraphPrincipalOpens
open scoped BigOperators
universe u v
variable (K : Type u) [Field K] [CharZero K]

local instance rawUUPuPairAmbientRing : CommRing (FirstOriginalReciprocalRawFour K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := FirstUProduct K)
local instance rawUUPuPairGraphRing (f : Fin 4 → Bool) : CommRing (OriginalRawFrameClosureRing K false f) :=
  Ideal.Quotient.commRing (RingHom.ker (wholeRawSameSideBaseDense K false f))

theorem originalRawUUPu_relative_slots (f g : Fin 4 → Bool) :
    ReciprocalFrame.PairAway.changingSlots (actualSixthRelativeFrameFlip f) (actualSixthRelativeFrameFlip g) =
      originalVFrameDiff f g := by
  ext j
  rw [ReciprocalFrame.PairAway.mem_changingSlots, originalVFrameDiff_mem]
  cases hs : actualSixthStandardFrame j <;> cases hf : f j <;> cases hg : g j <;>
    simp [actualSixthRelativeFrameFlip, hs, hf, hg]

def originalRawUUPuPairMark (f g : Fin 4 → Bool) :
    SixthActualAlternateLocalization K (actualSixthRelativeFrameFlip f) :=
  originalWholeRawUSixthPuRead K f (rawSameSideDen K false f (originalVFrameDiff f g))

theorem originalRawUUPuPairMark_read (f g : Fin 4 → Bool) :
    originalRawUUPuPairMark K f g = ReciprocalFrame.PairAway.mark
      (universalSixthGraphRatio K) (actualSixthRelativeFrameFlip f) (actualSixthRelativeFrameFlip g) := by
  rw [originalRawUUPuPairMark, rawSameSideDen, RawProjectiveMixedSwitch.denominator]
  simp only [map_prod]
  rw [ReciprocalFrame.PairAway.mark, originalRawUUPu_relative_slots]
  apply Finset.prod_congr rfl
  intro j _
  exact originalWholeRawUSixthPuRead_X K f j

theorem originalRawUUPuPairMark_unit_iff (f g : Fin 4 → Bool) {T : Type v} [CommRing T]
    (φ : SixthActualAlternateLocalization K (actualSixthRelativeFrameFlip f) →+* T) :
    IsUnit (φ (originalRawUUPuPairMark K f g)) ↔ IsUnit (φ
      (algebraMap (OldUPrincipal K) (SixthActualAlternateLocalization K (actualSixthRelativeFrameFlip f))
        (sixthActualAlternateDenominator K (actualSixthRelativeFrameFlip g)))) := by
  rw [originalRawUUPuPairMark_read]
  exact ReciprocalFrame.PairAway.unit_mark_iff
    (universalSixthGraphRatio K) (actualSixthRelativeFrameFlip f) (actualSixthRelativeFrameFlip g) φ

#print axioms originalRawUUPu_relative_slots
#print axioms originalRawUUPuPairMark_read
#print axioms originalRawUUPuPairMark_unit_iff

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
