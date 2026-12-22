import D5GeoKMUniversalOriginalVArbitraryFrameLocalizedCutCocycle
import HROriginalKMSecondOriginalVFrameUnion
import HROriginalKMResidualAmbientRingTransport

/-!
The actual quotient maps from a raw standard-frame ambient
localization to its *own* original graph localization.  They are
surjective and preserve the literal ambient refinements and flips;
this allows Scheme-level transport to use the verified ambient
identities, without independently postulating graph arrows.
-/

noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient.HROriginalKMOriginalVGraphAmbientRead

open W4Universal UniversalResidual HROriginalResidualAmbientFrameSlots HROriginalResidualAmbientRingTransport
open HROriginalSecondOriginalVFrameUnion
universe u
variable (K : Type u) [Field K] [CharZero K]

def originalGraphLocalizedAmbientRead (f : Frame) (J : Finset (Fin 4)) :
    AmbientOverlap K J →+* OriginalFrameSlotOpen K f J :=
  (originalVActualFrameLocalizedCutOwnEquiv K f J).toRingHom.comp
    (originalVActualFrameLocalizedCutMk K f J)

theorem originalGraphLocalizedAmbientRead_original (f : Frame) (J : Finset (Fin 4)) (a : Ambient K) :
    originalGraphLocalizedAmbientRead K f J (ambientOpen K J a) =
      originalFrameSlotRing K f J (ActualGraphCut.cutRead (actualOriginalVFrameRead K f) a) :=
  originalVActualFrameLocalizedCutOwnEquiv_read K f J a

theorem originalGraphLocalizedAmbientRead_surjective (f : Frame) (J : Finset (Fin 4)) :
    Function.Surjective (originalGraphLocalizedAmbientRead K f J) :=
  (originalVActualFrameLocalizedCutOwnEquiv K f J).surjective.comp Ideal.Quotient.mk_surjective

theorem originalGraphLocalizedAmbientRead_refine (f : Frame) (I J : Finset (Fin 4)) (h : I ⊆ J) :
    (originalFrameSlotRestrict K f I J h).comp (originalGraphLocalizedAmbientRead K f I) =
      (originalGraphLocalizedAmbientRead K f J).comp (ambientOverlapRefinement K I J h) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (switchDenominator K I))
  apply RingHom.ext
  intro a
  change originalFrameSlotRestrict K f I J h (originalGraphLocalizedAmbientRead K f I (ambientOpen K I a)) =
    originalGraphLocalizedAmbientRead K f J (ambientOverlapRefinement K I J h (ambientOpen K I a))
  rw [ambientOverlapRefinement_read, originalGraphLocalizedAmbientRead_original,
    originalGraphLocalizedAmbientRead_original, originalFrameSlotRestrict_read]

def originalGraphLocalizedOwnSwitch (f g : Frame) (J : Finset (Fin 4)) (h : frameDiff f g ⊆ J) :
    OriginalFrameSlotOpen K f J ≃+* OriginalFrameSlotOpen K g J :=
  ((originalVActualFrameLocalizedCutOwnEquiv K f J).symm.trans
    (originalVActualFrameLocalizedCutTransition K f g J h)).trans
      (originalVActualFrameLocalizedCutOwnEquiv K g J)

theorem originalGraphLocalizedOwnSwitch_ambient (f g : Frame) (J : Finset (Fin 4))
    (h : frameDiff f g ⊆ J) (a : AmbientOverlap K J) :
    originalGraphLocalizedOwnSwitch K f g J h (originalGraphLocalizedAmbientRead K f J a) =
      originalGraphLocalizedAmbientRead K g J (partialAmbientSwitch K J (frameDiff f g) a) := by
  let e := originalVActualFrameLocalizedCutOwnEquiv K f J
  let e' := originalVActualFrameLocalizedCutOwnEquiv K g J
  let t := originalVActualFrameLocalizedCutTransition K f g J h
  change e' (t (e.symm (e (originalVActualFrameLocalizedCutMk K f J a)))) =
    e' (originalVActualFrameLocalizedCutMk K g J (partialAmbientSwitch K J (frameDiff f g) a))
  rw [RingEquiv.symm_apply_apply]
  exact congrArg e' (originalVActualFrameLocalizedCutTransition_mk K f g J h a)

#print axioms originalGraphLocalizedAmbientRead_original
#print axioms originalGraphLocalizedAmbientRead_surjective
#print axioms originalGraphLocalizedAmbientRead_refine
#print axioms originalGraphLocalizedOwnSwitch_ambient

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient.HROriginalKMOriginalVGraphAmbientRead
