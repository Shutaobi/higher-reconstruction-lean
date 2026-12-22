import HROriginalKMRawAllExactPullbacks
import HROriginalKMRebaseActualPair
import HROriginalKMSixCompletedToArc

/-! The exact 32 original graph charts persist on the original arc
and its actual adic completion, by pullback of the original open
cover. The common schemes are the original graph pair rings *after
geometric pullback*, not new kernels after a possibly nonflat base
change. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.HROriginalKMRebaseActualPair
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMRawAtlasTwoBaseChanges

open HROriginalKMRawOriginalCoversSix HROriginalKMRawAllExactPullbacks HROriginalSecondSixthGlue
open HROriginalKMSixArcGlued HROriginalKMSixArcToOld HROriginalKMSixCompletedGlued HROriginalKMSixCompletedToArc
universe u
variable (K : Type u) [Field K] [CharZero K]
variable (t i : K) (hi : i ^ 2 = -1)

def originalRawArcCover : (originalSixArcGlued K t).OpenCover.{0} :=
  (actualRawFramesCoverSix K).pullback₁ (originalSixArcToOld K t)

def originalRawCompletedTowerCover : (originalSixCompletedGlued K t i hi).OpenCover.{0} :=
  (originalRawArcCover K t).pullback₁ (originalSixCompletedToArc K t i hi)

def originalRawCompletedToOldCover : (originalSixCompletedGlued K t i hi).OpenCover.{0} :=
  (actualRawFramesCoverSix K).pullback₁ (originalSixCompletedToArc K t i hi ≫ originalSixArcToOld K t)

theorem originalRawArc_pair_isPullback (a b : OriginalPublishedFrameIndex) :
    IsPullback
      (rebasedPairLeft (f := actualRawFrameIntoSix K a.1 a.2) (a := originalPublishedRawPair_left K a.1 b.1 a.2 b.2)
        (originalSixArcToOld K t))
      (rebasedPairRight (originalPublishedRawPair_isPullback K a.1 b.1 a.2 b.2)
        (originalSixArcToOld K t)) ((originalRawArcCover K t).f a) ((originalRawArcCover K t).f b) :=
  rebasedPair_isPullback (originalPublishedRawPair_isPullback K a.1 b.1 a.2 b.2) (originalSixArcToOld K t)

theorem originalRawCompleted_pair_isPullback (a b : OriginalPublishedFrameIndex) :
    IsPullback
      (rebasedPairLeft (f := actualRawFrameIntoSix K a.1 a.2) (a := originalPublishedRawPair_left K a.1 b.1 a.2 b.2)
        (originalSixCompletedToArc K t i hi ≫ originalSixArcToOld K t))
      (rebasedPairRight (originalPublishedRawPair_isPullback K a.1 b.1 a.2 b.2)
        (originalSixCompletedToArc K t i hi ≫ originalSixArcToOld K t))
      ((originalRawCompletedToOldCover K t i hi).f a) ((originalRawCompletedToOldCover K t i hi).f b) :=
  rebasedPair_isPullback (originalPublishedRawPair_isPullback K a.1 b.1 a.2 b.2)
    (originalSixCompletedToArc K t i hi ≫ originalSixArcToOld K t)

theorem originalRawCompleted_tower_pair_isPullback (a b : OriginalPublishedFrameIndex) :
    IsPullback
      (rebasedPairLeft (f := (originalRawArcCover K t).f a) (a := rebasedPairLeft (a := originalPublishedRawPair_left K a.1 b.1 a.2 b.2)
        (originalSixArcToOld K t)) (originalSixCompletedToArc K t i hi))
      (rebasedPairRight (originalRawArc_pair_isPullback K t a b) (originalSixCompletedToArc K t i hi))
      ((originalRawCompletedTowerCover K t i hi).f a) ((originalRawCompletedTowerCover K t i hi).f b) :=
  rebasedPair_isPullback (originalRawArc_pair_isPullback K t a b) (originalSixCompletedToArc K t i hi)

#print axioms originalRawArc_pair_isPullback
#print axioms originalRawCompleted_pair_isPullback
#print axioms originalRawCompleted_tower_pair_isPullback

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMRawAtlasTwoBaseChanges
