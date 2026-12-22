import HROriginalKMPublishedRawFrameCompletedSpec
import HROriginalKMLocalPullbackToGlobal
import HROriginalKMRelativeOpenCoverRanges

/-! Every actual original raw chart is an actual inverse image in
the independently iterated X_c, with all 32 affine charts covering
that scheme. This uses the fixed old graph and retains its maps. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedRawFrameCompletedAtlas
open HROriginalPublishedIndependentCompleted HROriginalPublishedRawFrameCompletedSpec
open HROriginalKMIndependentOldRawAtlas HROriginalKMRawAllExactPullbacks
open HROriginalKMMonoFamilyAtlas HROriginalKMLocalPullbackToGlobal HROriginalKMRelativeOpenCoverRanges
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

private theorem publishedIndependentOldIncl_open (a : OriginalPublishedFrameIndex) :
    IsOpenImmersion (independentOldRawChartIncl K a) :=
  (independentOldRawAtlas K).gluedIncl_open ⟨a⟩

local notation "g" => publishedIndependentCompletedToArc K c i hi ≫
  HROriginalPublishedIndependentArc.publishedIndependentArcToOld K c i hi

def publishedRawFrameCompletedIncl (a : OriginalPublishedFrameIndex) :
    publishedRawFrameCompleted K c i hi a ⟶ publishedIndependentCompleted K c i hi :=
  chartToGlobalBaseChange (publishedIndependentCompleted_overWire_isPullback K c i hi)
    (publishedRawFrameCompleted_isPullback K c i hi a)

theorem publishedRawFrameCompletedIncl_reads_target (a : OriginalPublishedFrameIndex) :
    publishedRawFrameCompletedIncl K c i hi a ≫ publishedIndependentCompletedContraction K c i hi =
      publishedRawFrameCompletedToTarget K c i hi a :=
  chartToGlobalBaseChange_reads_target _ _

theorem publishedRawFrameCompleted_inverse_image (a : OriginalPublishedFrameIndex) :
    IsPullback (publishedRawFrameCompletedIncl K c i hi a) (publishedRawFrameCompletedToOld K c i hi a)
      g (independentOldRawChartIncl K a) :=
  chartToGlobalBaseChange_isPullback _ _

theorem publishedRawFrameCompletedIncl_open (a : OriginalPublishedFrameIndex) :
    IsOpenImmersion (publishedRawFrameCompletedIncl K c i hi a) := by
  letI := publishedIndependentOldIncl_open K a
  rw [← (publishedRawFrameCompleted_inverse_image K c i hi a).isoPullback_hom_fst]
  infer_instance

theorem publishedRawFrameCompleted_charts_cover (x : publishedIndependentCompleted K c i hi) :
    ∃ (a : OriginalPublishedFrameIndex) (y : publishedRawFrameCompleted K c i hi a),
      (publishedRawFrameCompletedIncl K c i hi a).base y = x := by
  let C := (independentOldRawAtlas K).gluedCover
  obtain ⟨a, z, hz⟩ := C.exists_eq ((g).base x)
  letI := publishedIndependentOldIncl_open K a.down
  have ht : x ∈ Set.range (publishedRawFrameCompletedIncl K c i hi a.down).base := by
    rw [range_real_left_pullback (publishedRawFrameCompleted_inverse_image K c i hi a.down)]
    exact ⟨z, hz⟩
  obtain ⟨y, hy⟩ := ht
  exact ⟨a.down, y, hy⟩

def publishedRawFrameCompletedCover : Scheme.OpenCover.{0} (publishedIndependentCompleted K c i hi) :=
  Scheme.Cover.mkOfCovers OriginalPublishedFrameIndex (publishedRawFrameCompleted K c i hi)
    (publishedRawFrameCompletedIncl K c i hi) (publishedRawFrameCompleted_charts_cover K c i hi)
    (publishedRawFrameCompletedIncl_open K c i hi)

#print axioms publishedRawFrameCompleted_inverse_image
#print axioms publishedRawFrameCompletedIncl_reads_target
#print axioms publishedRawFrameCompleted_charts_cover
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedRawFrameCompletedAtlas
