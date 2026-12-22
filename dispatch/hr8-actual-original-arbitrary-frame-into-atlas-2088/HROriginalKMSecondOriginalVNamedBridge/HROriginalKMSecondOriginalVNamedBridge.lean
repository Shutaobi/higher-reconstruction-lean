import HROriginalKMSecondOriginalVFrameReadRefinement
import HROriginalKMSecondVAtlasPairs

/-!
A specified larger open of an original arbitrary frame maps to each
named pivot open by its actual reverse ratio transition. The maps to
the named pair are the same arrows used in the native five-atlas
gluing. The proof uses the actual larger/small-frame refinement and
an injective read into the same old dense ring.
-/

noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient.HROriginalSecondOriginalVNamedBridge

open W4Universal UniversalResidual
open HROriginalSecondPivotBands HROriginalSecondPivotUnion HROriginalSecondPivotLargeSquare
open HROriginalSecondOriginalVFrameUnion HROriginalSecondOriginalVFrameReadRefinement HROriginalSecondVAtlasPairs
universe u
variable (K : Type u) [Field K] [CharZero K]
variable (frame : Fin 4 → Bool)

def fromNamedPivotToLargerFrame (r : Fin 5) (B J : Finset (Fin 4))
    (hL : actualOriginalVChangingSlots frame r ⊆ J) (hB : B ⊆ J) :
    SwitchedPivot K r B →+* OriginalFrameSlotOpen K frame J :=
  (actualOriginalVFrameLargerPivotTransition K frame r J hL).symm.toRingHom.comp
    (replaceSlotOpen K r B J hB)

theorem fromNamedPivotToLargerFrame_reads_dense (r : Fin 5) (B J : Finset (Fin 4))
    (hL : actualOriginalVChangingSlots frame r ⊆ J) (hB : B ⊆ J) (a : SwitchedPivot K r B) :
    largerFrameFaithfulRead K frame r J hL (fromNamedPivotToLargerFrame K frame r B J hL hB a) =
      localizedResidualSigma K r B a := by
  let e := actualOriginalVFrameLargerPivotTransition K frame r J hL
  change localizedResidualSigma K r J (e (e.symm (replaceSlotOpen K r B J hB a))) = _
  rw [RingEquiv.apply_symm_apply]
  exact DFunLike.congr_fun (pivotRestriction_dense K r B J hB) a

theorem fromNamedPivotToLargerFrame_reads_small (r : Fin 5) (B J : Finset (Fin 4))
    (hL : actualOriginalVChangingSlots frame r ⊆ J) (hB : B ⊆ J) :
    (fromNamedPivotToLargerFrame K frame r B J hL hB).comp (openSwitchedPivot K r B) =
      (originalFrameSlotRestrict K frame (actualOriginalVChangingSlots frame r) J hL).comp
        ((actualOriginalVFramePivotTransition K frame r).symm.toRingHom.comp
          (openSwitchedPivot K r (actualOriginalVChangingSlots frame r))) := by
  let L := actualOriginalVChangingSlots frame r
  let e := actualOriginalVFrameLargerPivotTransition K frame r J hL
  let e₀ := actualOriginalVFramePivotTransition K frame r
  apply RingHom.ext
  intro a
  apply e.injective
  change e (e.symm (replaceSlotOpen K r B J hB (openSwitchedPivot K r B a))) =
    e (originalFrameSlotRestrict K frame L J hL (e₀.symm (openSwitchedPivot K r L a)))
  have he := DFunLike.congr_fun (actualOriginalVFrameLargerPivotTransition_refines K frame r J hL)
    (e₀.symm (openSwitchedPivot K r L a))
  change e (actualOriginalVFrameLargerCutRefinement K frame L J hL (e₀.symm (openSwitchedPivot K r L a))) =
    actualOriginalVNamedPivotRefinement K r L J hL (e₀ (e₀.symm (openSwitchedPivot K r L a))) at he
  rw [← nativeFrameRefinement_reads_original, ← nativeNamedRefinement_reads_original,
    RingEquiv.apply_symm_apply, replaceSlotOpen_read] at he
  rw [replaceSlotOpen_read, RingEquiv.apply_symm_apply]
  exact he.symm

theorem fromNamedPivotToLargerFrame_reads_pair (r s : Fin 5) (J : Finset (Fin 4))
    (hr : actualOriginalVChangingSlots frame r ⊆ J) (hs : actualOriginalVChangingSlots frame s ⊆ J)
    (hB : slotBand r s ⊆ J) (hB' : slotBand s r ⊆ J) :
    (fromNamedPivotToLargerFrame K frame r (slotBand r s) J hr hB).comp (vAtlasTRing K r s) =
      fromNamedPivotToLargerFrame K frame s (slotBand s r) J hs hB' := by
  apply RingHom.ext
  intro a
  apply largerFrameFaithfulRead_injective K frame r J hr
  calc
    _ = localizedResidualSigma K r (slotBand r s) (vAtlasTRing K r s a) :=
      fromNamedPivotToLargerFrame_reads_dense K frame r (slotBand r s) J hr hB (vAtlasTRing K r s a)
    _ = localizedResidualSigma K s (slotBand s r) a := vAtlasTRing_dense K r s a
    _ = largerFrameFaithfulRead K frame s J hs
      (fromNamedPivotToLargerFrame K frame s (slotBand s r) J hs hB' a) :=
      (fromNamedPivotToLargerFrame_reads_dense K frame s (slotBand s r) J hs hB' a).symm
    _ = _ := (DFunLike.congr_fun (largerFrameFaithfulRead_same K frame r s J hr hs) _).symm

#print axioms fromNamedPivotToLargerFrame_reads_dense
#print axioms fromNamedPivotToLargerFrame_reads_small
#print axioms fromNamedPivotToLargerFrame_reads_pair

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient.HROriginalSecondOriginalVNamedBridge
