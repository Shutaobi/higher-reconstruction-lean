import HROriginalKMRawUCoverNativeOpens

/-! The published standard original u-frame has no reciprocal flips.
Its actual D(Pu) source therefore maps isomorphically to the very same
original sixth chart. The iso is the existing open leg, not a replacement
for the original frame or localization. -/
open AlgebraicGeometry CategoryTheory
open scoped BigOperators
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth

open W4Universal UniversalResidual
open HROriginalKMPrincipalRingScheme HROriginalKMSixChartSurfaceRingDiagram
open HROriginalKMRawUCoverNativeOpens

universe u
variable (K : Type u) [Field K] [CharZero K]

theorem actualRawUPuStandardDenominator_one :
    sixthActualAlternateDenominator K
      (actualSixthRelativeFrameFlip actualSixthStandardFrame) = 1 := by
  change (∏ j : Fin 4, if actualSixthRelativeFrameFlip actualSixthStandardFrame j = true
    then universalSixthGraphRatio K j else 1) = 1
  simp [actualSixthRelativeFrameFlip]

theorem actualRawUPuToSixth_standard_isIso :
    IsIso (actualRawUPuToSixth K actualSixthStandardFrame) := by
  let R := OldUPrincipal K
  let S := SixthActualAlternateLocalization K
    (actualSixthRelativeFrameFlip actualSixthStandardFrame)
  let d : R := sixthActualAlternateDenominator K
    (actualSixthRelativeFrameFlip actualSixthStandardFrame)
  have hd : IsUnit d := by
    change IsUnit (sixthActualAlternateDenominator K
      (actualSixthRelativeFrameFlip actualSixthStandardFrame))
    rw [actualRawUPuStandardDenominator_one]
    exact isUnit_one
  letI : IsLocalization.Away d S := inferInstance
  let e : R ≃ₐ[R] S := IsLocalization.atUnit R S d hd
  have he : e.toRingEquiv.toRingHom = algebraMap R S := by
    apply RingHom.ext
    exact e.commutes
  change IsIso (exactSpecMap (algebraMap R S))
  rw [← he]
  change IsIso (exactSpecRingEquiv e.toRingEquiv).hom
  infer_instance

#print axioms actualRawUPuStandardDenominator_one
#print axioms actualRawUPuToSixth_standard_isIso

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
