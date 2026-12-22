import HROriginalKMPublishedRawFrameCompletedAtlas
import HROriginalKMPublishedCompletedSixAtlas
import HROriginalKMBaseChangedOldOverlap

/-! The genuine common refinement of the original 32 completed
frames and the native six completed charts, on the independently
iterated published scheme. Every mixed intersection is the base
change of the same mixed intersection on the original old model.
No affineness of an arbitrary intersection is assumed. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedMixedCompletedAtlas
open HROriginalKMIndependentOldRawAtlas HROriginalKMMonoFamilyAtlas HROriginalKMRawAllExactPullbacks
open HROriginalKMCompletedAffineOverIndependentOld HROriginalKMSixChartSurfaceRingDiagram HROriginalKMSixCompletedAffineWirePullbacks
open HROriginalPublishedIndependentCompleted HROriginalPublishedRawFrameCompletedSpec
open HROriginalPublishedRawFrameCompletedAtlas HROriginalPublishedCompletedSixAtlas
open HROriginalKMSixCompletedGlueTriple HROriginalKMBaseChangedOldOverlap HROriginalKMRelativeOpenCoverRanges
open HROriginalKMSixArcCartesian
universe u
variable (K : Type u) [Field K] [CharZero K]

local instance oldRaw_open (a : OriginalPublishedFrameIndex) : IsOpenImmersion (independentOldRawChartIncl K a) :=
  (independentOldRawAtlas K).gluedIncl_open ⟨a⟩

local instance oldSix_open (b : Option (Fin 5)) : IsOpenImmersion (originalSixChartIntoIndependentOld K b) := by
  letI : IsOpenImmersion (originalSixChartOpen K b) :=
    inferInstanceAs (IsOpenImmersion ((originalSixActualOpenCover K).f b))
  unfold originalSixChartIntoIndependentOld
  infer_instance

abbrev originalOldRawSixCommon (a : OriginalPublishedFrameIndex) (b : Option (Fin 5)) : Scheme.{u} :=
  pullback (independentOldRawChartIncl K a) (originalSixChartIntoIndependentOld K b)

abbrev oldRawSixLeft (a : OriginalPublishedFrameIndex) (b : Option (Fin 5)) :=
  pullback.fst (independentOldRawChartIncl K a) (originalSixChartIntoIndependentOld K b)
abbrev oldRawSixRight (a : OriginalPublishedFrameIndex) (b : Option (Fin 5)) :=
  pullback.snd (independentOldRawChartIncl K a) (originalSixChartIntoIndependentOld K b)

local instance oldRawSixLeft_open (a : OriginalPublishedFrameIndex) (b : Option (Fin 5)) :
    IsOpenImmersion (oldRawSixLeft K a b) := inferInstance

variable (c i : K) (hi : i ^ 2 = -1)

abbrev publishedRawSixCompletedCommon (a : OriginalPublishedFrameIndex) (b : Option (Fin 5)) : Scheme.{u} :=
  pullback (publishedRawFrameCompletedToOld K c i hi a) (oldRawSixLeft K a b)

def publishedRawSixCompletedLeft (a : OriginalPublishedFrameIndex) (b : Option (Fin 5)) :
    publishedRawSixCompletedCommon K c i hi a b ⟶ publishedRawFrameCompleted K c i hi a :=
  pullback.fst (publishedRawFrameCompletedToOld K c i hi a) (oldRawSixLeft K a b)

def publishedRawSixCompletedRight (a : OriginalPublishedFrameIndex) (b : Option (Fin 5)) :
    publishedRawSixCompletedCommon K c i hi a b ⟶ completedSixChart K c i hi b :=
  actualBaseChangedOverlapRight (publishedRawFrameCompleted_inverse_image K c i hi a)
    (publishedCompletedSixIncl_old_pullback K c i hi b)
    (IsPullback.of_hasPullback (independentOldRawChartIncl K a) (originalSixChartIntoIndependentOld K b))

theorem publishedRawSixCompletedRight_reads_old (a : OriginalPublishedFrameIndex) (b : Option (Fin 5)) :
    publishedRawSixCompletedRight K c i hi a b ≫ completedSixChartToOld K c i hi b =
      pullback.snd (publishedRawFrameCompletedToOld K c i hi a) (oldRawSixLeft K a b) ≫ oldRawSixRight K a b :=
  actualBaseChangedOverlap_right_reads_old _ _ _

theorem publishedRawSixCompleted_isPullback (a : OriginalPublishedFrameIndex) (b : Option (Fin 5)) :
    IsPullback (publishedRawSixCompletedLeft K c i hi a b) (publishedRawSixCompletedRight K c i hi a b)
      (publishedRawFrameCompletedIncl K c i hi a) (publishedCompletedSixIncl K c i hi b) :=
  actualBaseChangedOverlap_isPullback _ _ _

abbrev publishedRawSixCompletedIncl (a : OriginalPublishedFrameIndex) (b : Option (Fin 5)) :
    publishedRawSixCompletedCommon K c i hi a b ⟶ publishedIndependentCompleted K c i hi :=
  publishedRawSixCompletedLeft K c i hi a b ≫ publishedRawFrameCompletedIncl K c i hi a

theorem publishedRawSixCompletedIncl_open (a : OriginalPublishedFrameIndex) (b : Option (Fin 5)) :
    IsOpenImmersion (publishedRawSixCompletedIncl K c i hi a b) := by
  letI := publishedCompletedSixIncl_open K c i hi b
  letI : IsOpenImmersion (publishedRawSixCompletedLeft K c i hi a b) := by
    rw [← (publishedRawSixCompleted_isPullback K c i hi a b).isoPullback_hom_fst]
    infer_instance
  letI := publishedRawFrameCompletedIncl_open K c i hi a
  unfold publishedRawSixCompletedIncl
  infer_instance

theorem publishedRawSixCompleted_covers (x : publishedIndependentCompleted K c i hi) :
    ∃ (a : OriginalPublishedFrameIndex) (b : Option (Fin 5))
      (y : publishedRawSixCompletedCommon K c i hi a b),
      (publishedRawSixCompletedIncl K c i hi a b).base y = x := by
  obtain ⟨a, y, hy⟩ := publishedRawFrameCompleted_charts_cover K c i hi x
  obtain ⟨b, z, hz⟩ := publishedCompletedSixCover_points K c i hi x
  letI := publishedCompletedSixIncl_open K c i hi b
  have hr : y ∈ Set.range (publishedRawSixCompletedLeft K c i hi a b).base := by
    rw [range_real_left_pullback (publishedRawSixCompleted_isPullback K c i hi a b)]
    change (publishedRawFrameCompletedIncl K c i hi a).base y ∈ Set.range (publishedCompletedSixIncl K c i hi b).base
    rw [hy]
    exact ⟨z, hz⟩
  obtain ⟨w, hw⟩ := hr
  exact ⟨a, b, w, by rw [publishedRawSixCompletedIncl, Scheme.comp_base_apply, hw, hy]⟩

#print axioms publishedRawSixCompletedRight_reads_old
#print axioms publishedRawSixCompleted_isPullback
#print axioms publishedRawSixCompletedIncl_open
#print axioms publishedRawSixCompleted_covers
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedMixedCompletedAtlas
