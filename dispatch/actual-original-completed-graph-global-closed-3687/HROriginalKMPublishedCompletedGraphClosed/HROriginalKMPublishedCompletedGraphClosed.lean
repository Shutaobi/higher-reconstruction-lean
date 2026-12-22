import HROriginalKMPublishedCompletedGraphChartMap
import HROriginalKMStalkSurjectiveOverTargetCover

/-! The same independent completed published graph is a closed
subscheme of the true completed original projective ambient: all 32
chosen affine pullback maps are the certified old-closure base changes,
and closedness and all-stalk surjectivity descend on their true cover. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedCompletedAmbient
open HROriginalRawFiveGenerators HROriginalKMIndependentOldRawAtlas HROriginalKMRawAllExactPullbacks
open HROriginalPublishedIndependentCompleted HROriginalPublishedCompletedOverPolynomial
open HROriginalPublishedRawFrameCompletedSpec HROriginalPublishedRawFrameCompletedAtlas
open HROriginalKMOriginalRawGraphGlobalClosed HROriginalKMClosedOverTargetCover
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

theorem publishedCompletedChart_over_completed_ambient (a : OriginalPublishedFrameIndex) :
    IsPullback (publishedRawFrameCompletedIncl K c i hi a) (publishedRawCompletedChartIntoMarkedAffine K c i hi a)
      (publishedCompletedIntoAmbient K c i hi) (completedOriginalAmbientIncl K c i hi a) := by
  have h := (publishedCompletedChart_local_ambient_cartesian K c i hi a).paste_vert
    (independentOldRawChart_cartesian K a).flip
  change IsPullback (publishedRawCompletedChartIntoMarkedAffine K c i hi a)
    (publishedRawFrameCompletedToOld K c i hi a ≫ independentOldRawChartIncl K a)
    (completedAmbientLocalToOld K c i hi ≫ (literalOriginalAmbientOpenCover K).f a)
    (independentOldRawInAmbient K) at h
  have hOld := (publishedRawFrameCompleted_inverse_image K c i hi a).w
  change publishedRawFrameCompletedIncl K c i hi a ≫ publishedIndependentCompletedForgetToOld K c i hi =
    publishedRawFrameCompletedToOld K c i hi a ≫ independentOldRawChartIncl K a at hOld
  rw [← hOld, ← completedOriginalAmbientIncl_reads_old] at h
  exact (IsPullback.of_bot h (publishedCompletedChart_global_ambient_reads K c i hi a).symm
    (publishedCompletedIntoAmbient_isPullback K c i hi)).flip

def publishedCompletedGraphClosureData :
    Data (completedOriginalAmbientCover K c i hi) (publishedCompletedIntoAmbient K c i hi) where
  localSource a := publishedRawFrameCompleted K c i hi a
  intoSource a := publishedRawFrameCompletedIncl K c i hi a
  intoTarget a := publishedRawCompletedChartIntoMarkedAffine K c i hi a
  chart_pullback a := publishedCompletedChart_over_completed_ambient K c i hi a

theorem publishedCompletedGraphGloballyClosed :
    Topology.IsClosedEmbedding (publishedCompletedIntoAmbient K c i hi).base :=
  (publishedCompletedGraphClosureData K c i hi).global_closed
    (publishedRawCompletedChartIntoMarkedAffine_closed K c i hi)

theorem publishedCompletedGraph_all_stalk_surj (x : publishedIndependentCompleted K c i hi) :
    Function.Surjective ((publishedCompletedIntoAmbient K c i hi).stalkMap x).hom :=
  (publishedCompletedGraphClosureData K c i hi).global_stalk_surj
    (publishedRawCompletedChartIntoMarkedAffine_stalk K c i hi) x

#print axioms publishedCompletedChart_over_completed_ambient
#print axioms publishedCompletedGraphGloballyClosed
#print axioms publishedCompletedGraph_all_stalk_surj

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedCompletedAmbient
