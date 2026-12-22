import D5ActualOriginalRawUPuStandardAmbientScheme
import D5ActualOriginalRawUPuAmbientLegs
import D5ActualOriginalRawUPuStandardIso
import D5ActualIndependentOldWireSixCover

/-! The printed KM five-coordinate arrow is the actual old Pu
inclusion into the original independent ambient. Cancel only the
genuine standard no-flip Pu iso; the original five line maps then
agree on this single chart map. No other chart or global closure
is identified here. -/
open AlgebraicGeometry CategoryTheory
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth

open W4Universal UniversalResidual HROriginalKMSixChartSurfaceRingDiagram
open HROriginalKMIndependentOldRawAtlas HROriginalKMOriginalRawAmbientGlue
open HROriginalKMOriginalRawAmbientOpenRanges HROriginalKMOriginalRawGraphIntoAmbient
open HROriginalKMRawULandingPieces HROriginalKMRawUCoverNativeOpens
open HROriginalRawAmbientFiveFactor
universe u
variable (K : Type u) [Field K] [CharZero K]

def originalKMPrintedPuToOriginalAmbient :
    Spec (originalSixChartRing K none) ⟶ literalOriginalRawAmbient K :=
  originalKMPrintedPuToStandardAffineAmbient K ≫
    literalOriginalRawAmbientIncl K (asOriginalRawProjectiveFrame (false, actualSixthStandardFrame))

theorem originalKMPrintedPuToOriginalAmbient_eq :
    originalKMPrintedPuToOriginalAmbient K =
      independentOldWireSixIncl K none ≫ independentOldRawInAmbient K := by
  let f := actualSixthStandardFrame
  let a := actualRawUPuToSixth K f
  letI : IsIso a := actualRawUPuToSixth_standard_isIso K
  apply (cancel_epi a).mp
  calc
    a ≫ originalKMPrintedPuToOriginalAmbient K =
        actualRawUPuIncl K f ≫ originalRawFrameToGluedAmbient K (false, f) := by
      simpa only [originalKMPrintedPuToOriginalAmbient, originalRawFrameToGluedAmbient, Category.assoc] using
        congrArg (fun g : actualRawUPuChart K f ⟶ rawAmbientAffineSpec K =>
          g ≫ literalOriginalRawAmbientIncl K (asOriginalRawProjectiveFrame (false, f)))
          (actualRawUPuStandard_toPrintedAffineAmbient K).symm
    _ = (actualRawUPuLanding K f ≫ (nativeToIndependentOldRawIso K).hom) ≫ independentOldRawInAmbient K :=
      (actualRawUPuLanding_originalAmbient K f).symm
    _ = a ≫ (independentOldWireSixIncl K none ≫ independentOldRawInAmbient K) := by
      simp only [a, actualRawUPuLanding, independentOldWireSixIncl, originalSixChartOpen, Category.assoc]

theorem originalKMPrintedPu_originalLine (j : Option (Fin 4)) :
    (independentOldWireSixIncl K none ≫ independentOldRawInAmbient K) ≫ rawAmbientToLine K j =
      originalKMPrintedPuToStandardAffineAmbient K ≫
        rawChartToLine K (asOriginalRawProjectiveFrame (false, actualSixthStandardFrame)) j := by
  rw [← originalKMPrintedPuToOriginalAmbient_eq, originalKMPrintedPuToOriginalAmbient,
    Category.assoc, rawAmbientToLine_on_chart]

#print axioms originalKMPrintedPuToOriginalAmbient
#print axioms originalKMPrintedPuToOriginalAmbient_eq
#print axioms originalKMPrintedPu_originalLine

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
