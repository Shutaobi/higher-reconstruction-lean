import D5ActualOriginalCanonicalVFrameChartLift
import D5ActualOriginalCanonicalVRawPivotRead
import HROriginalKMRawOriginalCoversSix
import HROriginalKMCompletedAffineOverIndependentOld
import HROriginalKMOriginalRawGraphIntoAmbient

/-! The literal raw V-frame coordinate arrow is the same on the
native E_r inclusion and the independently glued original graph. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalRawFiveGenerators
open W4Universal UniversalResidual
open AlgebraicGeometry.Scheme.HROriginalKMTwoChartGlue
open HROriginalKMPrincipalRingScheme HROriginalKMRawVNativeLanding HROriginalKMRawOriginalCoversSix
open HROriginalKMOriginalRawGraphIntoAmbient HROriginalSecondSixthGlue HROriginalSecondPivotCommon
open HROriginalKMCompletedAffineOverIndependentOld HROriginalKMIndependentOldRawAtlas
open HROriginalKMSixChartSurfaceRingDiagram
open OriginalRatioAmbient.HROriginalSecondOriginalVFrameCover
open OriginalRatioAmbient.HROriginalSecondOriginalVFrameIntoAtlas
open OriginalRatioAmbient.HROriginalSecondVAtlasCommonGlued
universe u
variable (K : Type u) [Field K] [CharZero K]

theorem actualCanonicalVRawPivotMap_via_normalized (r : Fin 5) :
    exactSpecMap (actualCanonicalVRawPivotRead K r) =
      actualCanonicalVFrameChartLift K r ≫ originalVFramePatchIncl K (actualOriginalVFrameOfPivot r) r ≫
        (originalRawVNormalizedSpecIso K (actualOriginalVFrameOfPivot r)).inv := by
  let f := actualOriginalVFrameOfPivot r
  let e := originalWholeRawVNormalizedEquiv K f
  let m := (actualCanonicalVSwitchCollapse K r).comp
    (actualOriginalVFramePivotTransition K f r).toRingHom
  let n := actualOriginalVFramePivotOpenRead K f r
  change exactSpecMap ((m.comp n).comp e.toRingHom) =
    exactSpecMap m ≫ exactSpecMap n ≫ exactSpecMap e.toRingHom
  simp only [exactSpecMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp, RingHom.comp_assoc]

theorem actualCanonicalVRawPivotMap_reads_native (r : Fin 5) :
    exactSpecMap (actualCanonicalVRawPivotRead K r) ≫
      actualRawFrameIntoSix K true (actualOriginalVFrameOfPivot r) = literalSixChartIncl K (some r) := by
  let f := actualOriginalVFrameOfPivot r
  change exactSpecMap (actualCanonicalVRawPivotRead K r) ≫ originalRawVIntoSix K f = _
  rw [actualCanonicalVRawPivotMap_via_normalized, originalRawVIntoSix, originalRawVIntoVAtlas]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  simpa only [Category.assoc, literalSixChartIncl] using
    congrArg (fun g => g ≫ includeChart (oldCommonToVAtlas K) (oldVDenseUToPu K) false)
      (actualCanonicalVFrameChartLift_reads_atlas K r)

theorem actualCanonicalVRawPivotMap_reads_originalAmbient (r : Fin 5) :
    originalSixChartIntoIndependentOld K (some r) ≫ independentOldRawInAmbient K =
      exactSpecMap (actualCanonicalVRawPivotRead K r) ≫
        originalRawFrameToGluedAmbient K (actualCanonicalVRawFrame r) := by
  change (literalSixChartIncl K (some r) ≫ (nativeToIndependentOldRawIso K).hom) ≫
      independentOldRawInAmbient K = _
  rw [Category.assoc, nativeToIndependentOldRawIso_ambient, ← actualCanonicalVRawPivotMap_reads_native, Category.assoc]
  exact congrArg (exactSpecMap (actualCanonicalVRawPivotRead K r) ≫ ·)
    (originalRawGraphToGluedAmbient_reads K (actualCanonicalVRawFrame r))

#print axioms actualCanonicalVRawPivotMap_via_normalized
#print axioms actualCanonicalVRawPivotMap_reads_native
#print axioms actualCanonicalVRawPivotMap_reads_originalAmbient
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalRawFiveGenerators
end
