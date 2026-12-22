import HROriginalKMRawVNativeCommon
import HROriginalKMRawUTwoOpenOverlap
import HROriginalKMRestrictNativeOverlap

/-! Both actual pieces of an entire raw U-frame land in the original
six-chart scheme; their native target intersection is exactly the same
fixed dense scheme as their intersection in the source. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMRawULandingPieces

open HROriginalKMRawUCoverNativeOpens HROriginalKMRawUVDenseNative HROriginalKMRawUTwoOpenOverlap HROriginalKMRawVNativeLanding
open HROriginalKMRawVNativeCommon HROriginalKMRestrictNativeOverlap HROriginalKMPrincipalRingScheme
open HROriginalSecondSixthGlue HROriginalSecondToFirst HROriginalSecondPivotCommon HROriginalFirstRefinement
universe u
variable (K : Type u) [Field K] [CharZero K]
variable (f : Fin 4 → Bool)

def actualRawUVLanding : actualRawUVChart K f ⟶ literalSixChartScheme K :=
  actualRawUVToV K f ≫ originalRawVIntoSix K f

def actualRawUPuLanding : actualRawUPuChart K f ⟶ literalSixChartScheme K :=
  actualRawUPuToSixth K f ≫ literalSixChartIncl K none

theorem actualRawUVLanding_open : IsOpenImmersion (actualRawUVLanding K f) := by
  letI := actualRawUVToV_open K f
  letI := originalRawVIntoSix_open K f
  exact inferInstanceAs (IsOpenImmersion (actualRawUVToV K f ≫ originalRawVIntoSix K f))

theorem actualRawUPuLanding_open : IsOpenImmersion (actualRawUPuLanding K f) := by
  letI := actualRawUPuToSixth_open K f
  letI := literalSixChartIncl_open K none
  exact inferInstanceAs (IsOpenImmersion (actualRawUPuToSixth K f ≫ literalSixChartIncl K none))

theorem actualRawDense_alt_to_sixth :
    actualRawDenseToUPu K f ≫ actualRawUPuToSixth K f = oldVDenseUToPu K := by
  have h : (actualRawUPuDenseRead K f).comp
      (algebraMap (OldUPrincipal K) (SixthActualAlternateLocalization K (actualSixthRelativeFrameFlip f))) =
      (exactSixthVToOldVDenseU K).comp (oldUPrincipalVRead K) := by
    apply RingHom.ext
    intro x
    change exactReciprocalSixthCommonEquiv K
      (actualSixthAlternateVOpenEquiv K (actualSixthRelativeFrameFlip f)
        (algebraMap (SixthActualAlternateLocalization K (actualSixthRelativeFrameFlip f))
          (ActualSixthAlternateVOpen K (actualSixthRelativeFrameFlip f))
          (algebraMap (OldUPrincipal K) (SixthActualAlternateLocalization K (actualSixthRelativeFrameFlip f)) x))) =
      exactSixthVToOldVDenseU K (oldUPrincipalVRead K x)
    rw [actualSixthAlternateVOpenEquiv_read, sixthActualAlternateToCommon_base]
    rfl
  simp only [actualRawDenseToUPu, actualRawUPuToSixth, exactSpecMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp, h]
  rfl

theorem actualRawUTargetOverlap :
    IsPullback (actualRawDenseToUV K f) (actualRawDenseToUPu K f) (actualRawUVLanding K f) (actualRawUPuLanding K f) := by
  letI := actualRawUVToV_open K f
  letI := actualRawUPuToSixth_open K f
  exact exactOverlapRestricted (originalRawVIntoSix_sixth_pair K f)
    (actualRawDenseToUV K f) (actualRawDenseToUPu K f) (actualRawUVToV K f) (actualRawUPuToSixth K f)
    (actualRawDenseToUV_toV K f) (actualRawDense_alt_to_sixth K f)

#print axioms actualRawUVLanding_open
#print axioms actualRawUPuLanding_open
#print axioms actualRawDense_alt_to_sixth
#print axioms actualRawUTargetOverlap

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMRawULandingPieces
