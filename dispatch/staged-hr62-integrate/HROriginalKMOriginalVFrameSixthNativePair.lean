import HROriginalKMOriginalVFrameCommonAtlas
import HROriginalKMSecondSixthGlue

/-!
The true v-standard frame and the sixth chart meet in their literal
old D(U·Pv)=D(V·Pu), with both marks.  This is a native intersection
over the six-chart scheme, even before comparing all sixteen v frames.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.HROriginalKMTwoChartGlue
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMOriginalVFrameSixthNativePair

open W4Universal UniversalResidual HROriginalFirstRefinement HROriginalSecondSixthGlue
open HROriginalKMOriginalVFrameCommonNative HROriginalKMOriginalVFrameCommonAtlas
open OriginalRatioAmbient.HROriginalSecondOriginalVFrameCover
open OriginalRatioAmbient.HROriginalSecondOriginalVFrameIntoAtlas
open OriginalRatioAmbient.HROriginalSecondVAtlasCommonGlued
universe u
variable (K : Type u) [Field K] [CharZero K]
variable (frame : Fin 4 → Bool)

attribute [local instance] oldVDenseUToPu_open oldCommonToVAtlas_open

abbrev originalVFrameIntoSix : originalVFrameScheme K frame ⟶ literalSixChartScheme K :=
  originalVFrameIntoAtlas K frame ≫
    includeChart (oldCommonToVAtlas K) (oldVDenseUToPu K) false

theorem originalVFrame_sixth_pullback :
    IsPullback (frameCommonFromOldVDenseU K frame) (oldVDenseUToPu K)
      (originalVFrameIntoSix K frame) (literalSixChartIncl K none) := by
  simpa only [Category.id_comp, literalSixChartIncl] using
    (frameCommon_same_atlas_pullback K frame).paste_vert (literalSixChartCommonPullback K)

#print axioms originalVFrame_sixth_pullback

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMOriginalVFrameSixthNativePair
