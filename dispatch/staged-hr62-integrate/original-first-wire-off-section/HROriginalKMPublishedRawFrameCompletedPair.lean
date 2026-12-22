import HROriginalKMPublishedRawFrameCompletedAtlas
import HROriginalKMBaseChangedOldOverlap

/-! All 32×32 ordered intersections on the independently iterated
published X_c use the actual old raw overlap and its independent
two original arrows. The relative product is over the original
old chart, not a newly chosen dense scheme. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedRawFrameCompletedPair
open HROriginalPublishedIndependentCompleted HROriginalPublishedRawFrameCompletedSpec
open HROriginalPublishedRawFrameCompletedAtlas HROriginalKMIndependentOldRawAtlas
open HROriginalKMRawAllExactPullbacks HROriginalKMBaseChangedOldOverlap
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

private abbrev oldLeft (a b : OriginalPublishedFrameIndex) :=
  originalPublishedRawPair_left K a.1 b.1 a.2 b.2
private abbrev oldRight (a b : OriginalPublishedFrameIndex) :=
  originalPublishedRawPair_right K a.1 b.1 a.2 b.2

local instance oldLeft_open (a b : OriginalPublishedFrameIndex) : IsOpenImmersion (oldLeft K a b) :=
  independentOldRawPair_left_open K a b

abbrev publishedCompletedPair (a b : OriginalPublishedFrameIndex) : Scheme.{u} :=
  pullback (publishedRawFrameCompletedToOld K c i hi a) (oldLeft K a b)

def publishedCompletedPairToOld (a b : OriginalPublishedFrameIndex) :
    publishedCompletedPair K c i hi a b ⟶ originalPublishedRawPair K a.1 b.1 a.2 b.2 :=
  pullback.snd (publishedRawFrameCompletedToOld K c i hi a) (oldLeft K a b)

def publishedCompletedPairLeft (a b : OriginalPublishedFrameIndex) :
    publishedCompletedPair K c i hi a b ⟶ publishedRawFrameCompleted K c i hi a :=
  pullback.fst (publishedRawFrameCompletedToOld K c i hi a) (oldLeft K a b)

def publishedCompletedPairRight (a b : OriginalPublishedFrameIndex) :
    publishedCompletedPair K c i hi a b ⟶ publishedRawFrameCompleted K c i hi b :=
  actualBaseChangedOverlapRight (publishedRawFrameCompleted_inverse_image K c i hi a)
    (publishedRawFrameCompleted_inverse_image K c i hi b) (independentOldRawSchemePair K a b)

theorem publishedCompletedPair_left_reads_same_old (a b : OriginalPublishedFrameIndex) :
    publishedCompletedPairLeft K c i hi a b ≫ publishedRawFrameCompletedToOld K c i hi a =
      publishedCompletedPairToOld K c i hi a b ≫ oldLeft K a b :=
  pullback.condition

theorem publishedCompletedPair_right_reads_same_old (a b : OriginalPublishedFrameIndex) :
    publishedCompletedPairRight K c i hi a b ≫ publishedRawFrameCompletedToOld K c i hi b =
      publishedCompletedPairToOld K c i hi a b ≫ oldRight K a b :=
  actualBaseChangedOverlap_right_reads_old _ _ _

theorem publishedCompletedPair_actualIntersection (a b : OriginalPublishedFrameIndex) :
    IsPullback (publishedCompletedPairLeft K c i hi a b) (publishedCompletedPairRight K c i hi a b)
      (publishedRawFrameCompletedIncl K c i hi a) (publishedRawFrameCompletedIncl K c i hi b) :=
  actualBaseChangedOverlap_isPullback _ _ _

theorem publishedCompletedPair_ambient_target_commutes (a b : OriginalPublishedFrameIndex) :
    publishedCompletedPairLeft K c i hi a b ≫ publishedRawFrameCompletedToTarget K c i hi a =
      publishedCompletedPairRight K c i hi a b ≫ publishedRawFrameCompletedToTarget K c i hi b := by
  rw [← publishedRawFrameCompletedIncl_reads_target K c i hi a,
    ← publishedRawFrameCompletedIncl_reads_target K c i hi b, ← Category.assoc,
    (publishedCompletedPair_actualIntersection K c i hi a b).w, Category.assoc]

#print axioms publishedCompletedPair_left_reads_same_old
#print axioms publishedCompletedPair_right_reads_same_old
#print axioms publishedCompletedPair_actualIntersection
#print axioms publishedCompletedPair_ambient_target_commutes
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedRawFrameCompletedPair
