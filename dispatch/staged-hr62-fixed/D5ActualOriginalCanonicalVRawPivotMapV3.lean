import D5ActualOriginalCanonicalVRawPivotArrow
import HROriginalKMRawOriginalCoversSix
import HROriginalKMCompletedAffineOverIndependentOld
import HROriginalKMOriginalRawGraphIntoAmbient

/-! The same typed raw V-frame arrow reads both the native named
pivot and the independently glued original ambient. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalRawFiveGenerators
open W4Universal UniversalResidual
open AlgebraicGeometry.Scheme.HROriginalKMTwoChartGlue
open HROriginalKMRawVNativeLanding HROriginalKMRawOriginalCoversSix
open HROriginalKMOriginalRawGraphIntoAmbient HROriginalSecondSixthGlue HROriginalSecondPivotCommon
open HROriginalKMCompletedAffineOverIndependentOld HROriginalKMIndependentOldRawAtlas
open HROriginalFirstRefinement
open OriginalRatioAmbient.HROriginalSecondOriginalVFrameCover
open OriginalRatioAmbient.HROriginalSecondOriginalVFrameIntoAtlas
open OriginalRatioAmbient.HROriginalSecondVAtlasCommonGlued
universe u
variable (K : Type u) [Field K] [CharZero K]

theorem actualCanonicalVRawPivotMap_reads_native (r : Fin 5) :
    actualCanonicalVRawPivotArrow K r ≫
      actualRawFrameIntoSix K true (actualOriginalVFrameOfPivot r) = literalSixChartIncl K (some r) := by
  let f := actualOriginalVFrameOfPivot r
  letI := oldCommonToVAtlas_open K
  letI := oldVDenseUToPu_open K
  let d := includeChart (oldCommonToVAtlas K) (oldVDenseUToPu K) false
  change actualCanonicalVRawPivotArrow K r ≫ originalRawVIntoSix K f = _
  rw [actualCanonicalVRawPivotMap_via_normalized, originalRawVIntoSix, originalRawVIntoVAtlas]
  calc
    _ = (actualCanonicalVFrameChartLift K r ≫ originalVFramePatchIncl K f r ≫ originalVFrameIntoAtlas K f) ≫ d := by
      let e := originalRawVNormalizedSpecIso K f
      simp only [Category.assoc]
      change actualCanonicalVFrameChartLift K r ≫ originalVFramePatchIncl K f r ≫
        e.inv ≫ e.hom ≫ originalVFrameIntoAtlas K f ≫ d =
          actualCanonicalVFrameChartLift K r ≫ originalVFramePatchIncl K f r ≫ originalVFrameIntoAtlas K f ≫ d
      rw [Iso.inv_hom_id_assoc]
    _ = _ := congrArg (· ≫ d) (actualCanonicalVFrameChartLift_reads_atlas K r)

theorem actualCanonicalVRawPivotMap_reads_originalAmbient (r : Fin 5) :
    originalSixChartIntoIndependentOld K (some r) ≫ independentOldRawInAmbient K =
      actualCanonicalVRawPivotArrow K r ≫ originalRawFrameToGluedAmbient K (actualCanonicalVRawFrame r) := by
  change (literalSixChartIncl K (some r) ≫ (nativeToIndependentOldRawIso K).hom) ≫
      independentOldRawInAmbient K = _
  rw [Category.assoc, nativeToIndependentOldRawIso_ambient, ← actualCanonicalVRawPivotMap_reads_native, Category.assoc]
  exact congrArg (actualCanonicalVRawPivotArrow K r ≫ ·)
    (originalRawGraphToGluedAmbient_reads K (actualCanonicalVRawFrame r))

#print axioms actualCanonicalVRawPivotMap_reads_native
#print axioms actualCanonicalVRawPivotMap_reads_originalAmbient
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalRawFiveGenerators
end
