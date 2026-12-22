import HROriginalKMRawUUExactPullback
import HROriginalKMRawUVExactPullback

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

abbrev OriginalPublishedFrameIndex := Bool × (Fin 4 → Bool)

def originalPublishedRawPair : (s t : Bool) → (f g : Fin 4 → Bool) → Scheme.{u}
  | false, false, f, g => RawSamePairScheme K false f (originalVFrameDiff f g)
  | true, true, f, g => RawSamePairScheme K true f (originalVFrameDiff f g)
  | false, true, f, g => RawMixedPairScheme K false f (originalVFrameDiff f g)
  | true, false, f, g => RawMixedPairScheme K true f (originalVFrameDiff f g)

def originalPublishedRawPair_left : (s t : Bool) → (f g : Fin 4 → Bool) →
    originalPublishedRawPair K s t f g ⟶ originalRawFrameClosureSpec K s f
  | false, false, f, g => rawSamePairLeft K false f (originalVFrameDiff f g)
  | true, true, f, g => rawSamePairLeft K true f (originalVFrameDiff f g)
  | false, true, f, g => rawMixedPairLeft K false f (originalVFrameDiff f g)
  | true, false, f, g => rawMixedPairLeft K true f (originalVFrameDiff f g)

def originalPublishedRawPair_right : (s t : Bool) → (f g : Fin 4 → Bool) →
    originalPublishedRawPair K s t f g ⟶ originalRawFrameClosureSpec K t g
  | false, false, f, g => rawSamePairRight K false f g _ (originalFrameDiff_reverse_subset f g)
  | true, true, f, g => rawSamePairRight K true f g _ (originalFrameDiff_reverse_subset f g)
  | false, true, f, g => rawMixedPairRight K false true f g _ (originalFrameDiff_reverse_subset f g)
  | true, false, f, g => rawMixedPairRight K true false f g _ (originalFrameDiff_reverse_subset f g)

theorem originalPublishedRawPair_isPullback (s t : Bool) (f g : Fin 4 → Bool) :
    IsPullback (originalPublishedRawPair_left K s t f g) (originalPublishedRawPair_right K s t f g)
      (actualRawFrameIntoSix K s f) (actualRawFrameIntoSix K t g) := by
  cases s <;> cases t
  · exact rawUU_exact_pullback K f g
  · exact rawUV_exact_pullback K f g
  · exact rawVU_exact_pullback K f g
  · exact rawVV_exact_pullback K f g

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
