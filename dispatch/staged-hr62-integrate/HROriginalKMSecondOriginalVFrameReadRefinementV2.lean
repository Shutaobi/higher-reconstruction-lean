import HROriginalKMSecondOriginalVFrameUnion
import D5GeoKMUniversalOriginalVActualArbitraryLargerPivotCompatibility
import HROriginalKMSecondPivotUnion

/-!
The native open maps are literally the restrictions used in the exact
arbitrary-frame graph comparison. Every realization of the larger
same-frame cut in a named pivot has the same faithful old dense read.
This means equality of actual whole affine morphisms, not only
agreement at the field-valued points of the open cover.
-/

noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient.HROriginalSecondOriginalVFrameReadRefinement

open W4Universal UniversalResidual HROriginalSecondPivotUnion HROriginalSecondOriginalVFrameUnion
universe u
variable (K : Type u) [Field K] [CharZero K]

omit [CharZero K] in
theorem nativeFrameRefinement_reads_original (frame : Fin 4 → Bool) (L J : Finset (Fin 4)) (h : L ⊆ J) :
    originalFrameSlotRestrict K frame L J h = actualOriginalVFrameLargerCutRefinement K frame L J h := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (originalFrameSlotDenominator K frame L))
  apply RingHom.ext
  intro a
  change originalFrameSlotRestrict K frame L J h (originalFrameSlotRing K frame L a) =
    actualOriginalVFrameLargerCutRefinement K frame L J h (actualOriginalVFrameLargerCutRead K frame L a)
  rw [originalFrameSlotRestrict_read, actualOriginalVFrameLargerCutRefinement_read]
  rfl

theorem nativeNamedRefinement_reads_original (r : Fin 5) (L J : Finset (Fin 4)) (h : L ⊆ J) :
    replaceSlotOpen K r L J h = actualOriginalVNamedPivotRefinement K r L J h := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (pivotSwitchDenominator K r L))
  apply RingHom.ext
  intro x
  obtain ⟨a, ha⟩ := ambientResidual_surjective K r x
  rw [← ha]
  change replaceSlotOpen K r L J h (openSwitchedPivot K r L (ambientResidualRead K r a)) =
    actualOriginalVNamedPivotRefinement K r L J h (openSwitchedPivot K r L (ambientResidualRead K r a))
  rw [replaceSlotOpen_read, ← localizedAmbientPivotRead_on_base K r L,
    actualOriginalVNamedPivotRefinement_ambient, ambientOverlapRefinement_read,
    localizedAmbientPivotRead_on_base]

def largerFrameFaithfulRead (frame : Fin 4 → Bool) (r : Fin 5) (J : Finset (Fin 4))
    (hL : actualOriginalVChangingSlots frame r ⊆ J) :
    OriginalFrameSlotOpen K frame J →+* OldVDense K :=
  (localizedResidualSigma K r J).comp (actualOriginalVFrameLargerPivotTransition K frame r J hL).toRingHom

theorem largerFrameFaithfulRead_injective (frame : Fin 4 → Bool) (r : Fin 5) (J : Finset (Fin 4))
    (hL : actualOriginalVChangingSlots frame r ⊆ J) : Function.Injective (largerFrameFaithfulRead K frame r J hL) :=
  (localizedResidualSigma_injective K r J).comp (actualOriginalVFrameLargerPivotTransition K frame r J hL).injective

theorem largerFrameFaithfulRead_on_original (frame : Fin 4 → Bool) (r : Fin 5) (J : Finset (Fin 4))
    (hL : actualOriginalVChangingSlots frame r ⊆ J) (a : Ambient K) :
    largerFrameFaithfulRead K frame r J hL
      (originalFrameSlotRing K frame J (Ideal.Quotient.mk (RingHom.ker (actualOriginalVFrameRead K frame)) a)) =
        actualOriginalVFrameRead K frame a := by
  change localizedResidualSigma K r J
    (actualOriginalVFrameLargerPivotTransition K frame r J hL
      (actualOriginalVFrameLargerCutRead K frame J
        (Ideal.Quotient.mk (RingHom.ker (actualOriginalVFrameRead K frame)) a))) = _
  rw [actualOriginalVFrameLargerPivotTransition_ambient]
  have e := DFunLike.congr_fun (originalVArbitraryCommonDense_original_read K frame r J hL) a
  change localizedGraphGamma K r J
    (partialAmbientSwitch K J (actualOriginalVChangingSlots frame r) (ambientOpen K J a)) =
      actualOriginalVFrameRead K frame a at e
  rw [localizedGraphGamma_factor_pivot] at e
  exact e

theorem largerFrameFaithfulRead_same (frame : Fin 4 → Bool) (r s : Fin 5) (J : Finset (Fin 4))
    (hr : actualOriginalVChangingSlots frame r ⊆ J) (hs : actualOriginalVChangingSlots frame s ⊆ J) :
    largerFrameFaithfulRead K frame r J hr = largerFrameFaithfulRead K frame s J hs := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (originalFrameSlotDenominator K frame J))
  apply Ideal.Quotient.ringHom_ext
  apply RingHom.ext
  intro a
  exact (largerFrameFaithfulRead_on_original K frame r J hr a).trans
    (largerFrameFaithfulRead_on_original K frame s J hs a).symm

#print axioms nativeFrameRefinement_reads_original
#print axioms nativeNamedRefinement_reads_original
#print axioms largerFrameFaithfulRead_injective
#print axioms largerFrameFaithfulRead_on_original
#print axioms largerFrameFaithfulRead_same

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient.HROriginalSecondOriginalVFrameReadRefinement
