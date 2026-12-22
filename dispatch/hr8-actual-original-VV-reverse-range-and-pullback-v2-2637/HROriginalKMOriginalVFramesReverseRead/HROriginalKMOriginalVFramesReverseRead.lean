import HROriginalKMOriginalVFramesReverseRange
import D5GeoKMOriginalVFramePivotReverseRange

/-! The two Scheme maps used at one same named pivot are the actual
ring maps used in the all-prime reverse range computation. -/
open AlgebraicGeometry CategoryTheory
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient.HROriginalKMOriginalVFramesReverseRead

open W4Universal UniversalResidual
open HROriginalSecondOriginalVFrameCover HROriginalSecondOriginalVFrameLanding
open HROriginalSecondOriginalVFrameIntoAtlas HROriginalSecondOriginalVFrameUnion
open HROriginalKMOriginalVFramesReverseRange
universe u
variable (K : Type u) [Field K] [CharZero K]

theorem originalVSwitchedToWhole_ring (f : Fin 4 → Bool) (i : Fin 5) :
    originalVSwitchedToWhole K f i = Spec.map (CommRingCat.ofHom (actualOriginalVFramePivotToRing K f i)) := by
  change Spec.map (CommRingCat.ofHom (actualOriginalVFramePivotTransition K f i).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (actualOriginalVFramePivotOpenRead K f i)) = _
  rw [actualOriginalVFramePivotToRing, CommRingCat.ofHom_comp, Spec.map_comp]

theorem originalVFrames_exact_reverse (f g : Fin 4 → Bool)
    (x : originalVFrameScheme K f) (y : originalVFrameScheme K g)
    (h : (originalVFrameIntoAtlas K f).base x = (originalVFrameIntoAtlas K g).base y) :
    x ∈ PrimeSpectrum.basicOpen (originalFrameSlotDenominator K f (originalVFrameDiff f g)) := by
  refine originalVFrames_reverse_from_named K f g ?_ x y h
  intro i z w hw
  rw [originalVSwitchedToWhole_ring]
  exact actualOriginalVFramePivotOverlap_reverseRange K f g i z w hw

#print axioms originalVSwitchedToWhole_ring
#print axioms originalVFrames_exact_reverse

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient.HROriginalKMOriginalVFramesReverseRead
