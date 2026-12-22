import HROriginalKMRawUUExactPullback
import HROriginalKMRawUVExactPullback
import HROriginalKMOriginalRawLiteralPair

/-! All ordered pairs of the actual 2 × 16 published raw affine
frames are genuine native pullbacks in the same glued six-chart
scheme. Same-side pairs do not invert the first ratio. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMRawAllExactPullbacks

open UniversalResidual HROriginalSecondSixthGlue HROriginalKMRawOriginalCoversSix
open HROriginalKMRawNativeSamePair HROriginalKMRawNativeMixedPair
open HROriginalKMRawUUExactPullback HROriginalKMRawUVExactPullback HROriginalKMRawVVExactPullback
universe u
variable (K : Type u) [Field K] [CharZero K]

theorem originalPublishedRawPair_isPullback (s t : Bool) (f g : Fin 4 → Bool) :
    IsPullback (originalPublishedRawPair_left K s t f g) (originalPublishedRawPair_right K s t f g)
      (actualRawFrameIntoSix K s f) (actualRawFrameIntoSix K t g) := by
  cases s <;> cases t
  · exact rawUU_exact_pullback K f g
  · exact rawUV_exact_pullback K f g
  · exact rawVU_exact_pullback K f g
  · exact rawVV_exact_pullback K f g

attribute [local instance] actualRawFrameIntoSix_open

def originalPublishedRawPair_nativeIso (a b : OriginalPublishedFrameIndex) :
    originalPublishedRawPair K a.1 b.1 a.2 b.2 ≅
      pullback (actualRawFrameIntoSix K a.1 a.2) (actualRawFrameIntoSix K b.1 b.2) :=
  (originalPublishedRawPair_isPullback K a.1 b.1 a.2 b.2).isoPullback

theorem originalPublishedRawPair_nativeIso_left (a b : OriginalPublishedFrameIndex) :
    (originalPublishedRawPair_nativeIso K a b).hom ≫
      pullback.fst (actualRawFrameIntoSix K a.1 a.2) (actualRawFrameIntoSix K b.1 b.2) =
    originalPublishedRawPair_left K a.1 b.1 a.2 b.2 :=
  (originalPublishedRawPair_isPullback K a.1 b.1 a.2 b.2).isoPullback_hom_fst

theorem originalPublishedRawPair_nativeIso_right (a b : OriginalPublishedFrameIndex) :
    (originalPublishedRawPair_nativeIso K a b).hom ≫
      pullback.snd (actualRawFrameIntoSix K a.1 a.2) (actualRawFrameIntoSix K b.1 b.2) =
    originalPublishedRawPair_right K a.1 b.1 a.2 b.2 :=
  (originalPublishedRawPair_isPullback K a.1 b.1 a.2 b.2).isoPullback_hom_snd

#print axioms originalPublishedRawPair_isPullback
#print axioms originalPublishedRawPair_nativeIso_left
#print axioms originalPublishedRawPair_nativeIso_right

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMRawAllExactPullbacks
