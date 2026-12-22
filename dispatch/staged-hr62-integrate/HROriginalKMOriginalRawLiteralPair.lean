import HROriginalKMRawVVExactPullback
import HROriginalKMRawNativeMixedPair

/-! The published raw ordered pair rings and both *original* legs.
The same-side branch does not invert the first mark. Native
pullbacks into the six-cover are a separate theorem, and are
not needed to compare these exact legs with the ambient. -/

open AlgebraicGeometry CategoryTheory
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMRawAllExactPullbacks

open UniversalResidual HROriginalKMRawNativeSamePair HROriginalKMRawNativeMixedPair HROriginalKMRawVVExactPullback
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

#print axioms originalPublishedRawPair_left
#print axioms originalPublishedRawPair_right

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMRawAllExactPullbacks
