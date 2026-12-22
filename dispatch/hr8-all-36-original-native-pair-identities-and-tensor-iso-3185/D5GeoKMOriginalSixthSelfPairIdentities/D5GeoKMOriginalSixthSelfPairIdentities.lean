import HROriginalKMSixCompletedPairSwap
import HROriginalKMOriginalArcChartFunctorLaws

/-! The sixth chart's two original completed self-pair maps are
literally identities, without any reciprocal V inversion. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalSixCompletedNativePairRoster
open CategoryTheory CategoryTheory.Limits
open HigherReconstruction.D5Contact.Formal.Geometry
open HROriginalKMSixChartSurfaceRingDiagram HROriginalKMSixArcPairPrincipal
open HROriginalKMSixCompletedPairPrincipal HROriginalKMSixCompletedPairSwap
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMOriginalArcChartCompletedRings
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMOriginalArcChartFunctorLaws
universe u
variable {K : Type u} [Field K] [CharZero K]
variable (c : K) (i : {z : K // z ^ 2 = -1})

theorem originalSixthSelfTensorFst :
    CommRingCat.ofHom (originalSixCompletedPairFstMap K c none none i.1 i.2) =
      𝟙 (CommRingCat.of (secondCompletedArcTensor c (originalSixSurfaceWhole K none) i.1 i.2)) :=
  congrArg CommRingCat.ofHom (secondArcMap_id c (originalSixSurfaceWhole K none) i.1 i.2)

theorem originalSixthSelfTensorSnd :
    CommRingCat.ofHom (originalSixCompletedPairSndMap K c none none i.1 i.2) =
      𝟙 (CommRingCat.of (secondCompletedArcTensor c (originalSixSurfaceWhole K none) i.1 i.2)) :=
  congrArg CommRingCat.ofHom (secondArcMap_id c (originalSixSurfaceWhole K none) i.1 i.2)

#print axioms originalSixthSelfTensorFst
#print axioms originalSixthSelfTensorSnd
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalSixCompletedNativePairRoster
