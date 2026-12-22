import HROriginalKMOriginalVGraphNamedFrames
import HROriginalKMOriginalVGraphRawTriple
import HROriginalKMSecondVAtlasPairs

/-!
The old dense reading compares the two native pair diagrams:
the independently glued original standard frames and the five
selected named pivot charts.  All four maps retain their true kernels,
so injectivity into the same old dense ring identifies the transition.
-/

noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient.HROriginalKMOriginalVGraphNamedPairs

open W4Universal UniversalResidual HROriginalResidualAmbientFrameSlots HROriginalResidualAmbientRingTransport
open HROriginalSecondPivotBands HROriginalSecondVAtlasPairs HROriginalSecondOriginalVFrameUnion
open HROriginalKMOriginalVGraphNamedFrames HROriginalKMOriginalVGraphTransport
open HROriginalKMOriginalVGraphRawTriple HROriginalKMOriginalVGraphAmbientRead
universe u
variable (K : Type u) [Field K] [CharZero K]

private theorem frameLocalizedDense_refine (f : Frame) (I J : Finset (Fin 4)) (h : I ⊆ J) :
    (originalVActualFrameLocalizedRead K f J).comp (ambientOverlapRefinement K I J h) =
      originalVActualFrameLocalizedRead K f I := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (switchDenominator K I))
  apply RingHom.ext
  intro a
  change originalVActualFrameLocalizedRead K f J (ambientOverlapRefinement K I J h (ambientOpen K I a)) =
    originalVActualFrameLocalizedRead K f I (ambientOpen K I a)
  rw [ambientOverlapRefinement_read, originalVActualFrameLocalizedRead_original,
    originalVActualFrameLocalizedRead_original]

private theorem namedFrameLocalizedDense_reads (i : Fin 5) (J : Finset (Fin 4)) (a : AmbientOverlap K J) :
    localizedResidualSigma K i J (namedFrameLocalizedCutEquiv K i J
      (originalGraphLocalizedAmbientRead K (namedFrame i) J a)) =
    originalVActualFrameLocalizedRead K (namedFrame i) J a := by
  rw [namedFrameLocalizedCutEquiv_read]
  change ((localizedResidualSigma K i J).comp (localizedAmbientPivotRead K i J)) a = _
  rw [← localizedGraphGamma_factor_pivot]
  exact (DFunLike.congr_fun (namedFrame_localized_dense K i J) a).symm

theorem graphNamedTransport_reads_dense (i j : Fin 5) (I J : Finset (Fin 4))
    (hIJ : I ⊆ J) (hij : frameDiff (namedFrame i) (namedFrame j) ⊆ J)
    (x : OriginalFrameSlotOpen K (namedFrame i) I) :
    localizedResidualSigma K j J (namedFrameLocalizedCutEquiv K j J
        (originalGraphTransport K (namedFrame i) (namedFrame j) I J hIJ hij x)) =
      localizedResidualSigma K i I (namedFrameLocalizedCutEquiv K i I x) := by
  obtain ⟨a, rfl⟩ := originalGraphLocalizedAmbientRead_surjective K (namedFrame i) I x
  rw [originalGraphTransport_ambient, namedFrameLocalizedDense_reads, namedFrameLocalizedDense_reads]
  change originalVActualFrameLocalizedRead K (namedFrame j) J
      (partialAmbientSwitch K J (frameDiff (namedFrame i) (namedFrame j)) (ambientOverlapRefinement K I J hIJ a)) =
    originalVActualFrameLocalizedRead K (namedFrame i) I a
  have h := DFunLike.congr_fun (originalVActualFrameLocalizedRead_same_switch K
    (namedFrame i) (namedFrame j) J hij) (ambientOverlapRefinement K I J hIJ a)
  exact h.symm.trans (DFunLike.congr_fun (frameLocalizedDense_refine K (namedFrame i) I J hIJ) a)

private def switchedPivotCast (i : Fin 5) (I J : Finset (Fin 4)) (h : I = J) :
    SwitchedPivot K i I ≃+* SwitchedPivot K i J := by
  subst J
  exact RingEquiv.refl _

private theorem switchedPivotCast_dense (i : Fin 5) (I J : Finset (Fin 4)) (h : I = J) (x : SwitchedPivot K i I) :
    localizedResidualSigma K i J (switchedPivotCast K i I J h x) = localizedResidualSigma K i I x := by
  subst J
  rfl

private theorem switchedPivotCast_read (i : Fin 5) (I J : Finset (Fin 4)) (h : I = J) (a : EAt K i) :
    switchedPivotCast K i I J h (openSwitchedPivot K i I a) = openSwitchedPivot K i J a := by
  subst J
  rfl

def namedPairGraphEquiv (i j : Fin 5) :
    OriginalFrameSlotOpen K (namedFrame i) (frameDiff (namedFrame i) (namedFrame j)) ≃+*
      SwitchedPivot K i (slotBand i j) :=
  (namedFrameLocalizedCutEquiv K i (frameDiff (namedFrame i) (namedFrame j))).trans
    (switchedPivotCast K i _ _ (namedFrame_difference i j))

theorem namedPairGraph_read_base (i j : Fin 5) :
    (namedPairGraphEquiv K i j).toRingHom.comp
        (originalFrameSlotRing K (namedFrame i) (frameDiff (namedFrame i) (namedFrame j))) =
      (openSwitchedPivot K i (slotBand i j)).comp (namedFrameCutEquiv K i).toRingHom := by
  let I := frameDiff (namedFrame i) (namedFrame j)
  let e := namedFrameLocalizedCutEquiv K i I
  let t := switchedPivotCast K i I (slotBand i j) (namedFrame_difference i j)
  apply RingHom.ext
  intro x
  change t (e (originalFrameSlotRing K (namedFrame i) I x)) =
    openSwitchedPivot K i (slotBand i j) (namedFrameCutEquiv K i x)
  have h := DFunLike.congr_fun (namedFrameLocalizedCutEquiv_overBase K i I) x
  change e (originalFrameSlotRing K (namedFrame i) I x) = openSwitchedPivot K i I (namedFrameCutEquiv K i x) at h
  rw [h]
  exact switchedPivotCast_read K i I (slotBand i j) (namedFrame_difference i j) _

theorem namedPairGraphTransition_exact (i j : Fin 5) :
    (namedPairGraphEquiv K i j).toRingHom.comp (graphPairRing K (namedFrame i) (namedFrame j)) =
      (vAtlasTRing K i j).comp (namedPairGraphEquiv K j i).toRingHom := by
  let f := namedFrame i
  let g := namedFrame j
  let I := frameDiff g f
  let J := frameDiff f g
  have hik : I ⊆ J := le_of_eq (frameDiff_symm g f)
  apply RingHom.ext
  intro x
  apply localizedResidualSigma_injective K i (slotBand i j)
  change localizedResidualSigma K i (slotBand i j)
      (namedPairGraphEquiv K i j (graphPairRing K f g x)) =
    localizedResidualSigma K i (slotBand i j) (vAtlasTRing K i j (namedPairGraphEquiv K j i x))
  rw [vAtlasTRing_dense]
  change localizedResidualSigma K i (slotBand i j) (switchedPivotCast K i J (slotBand i j)
      (namedFrame_difference i j) (namedFrameLocalizedCutEquiv K i J (graphPairRing K f g x))) =
    localizedResidualSigma K j (slotBand j i) (switchedPivotCast K j I (slotBand j i)
      (namedFrame_difference j i) (namedFrameLocalizedCutEquiv K j I x))
  rw [switchedPivotCast_dense, switchedPivotCast_dense]
  exact graphNamedTransport_reads_dense K j i I J hik hik x

#print axioms graphNamedTransport_reads_dense
#print axioms namedPairGraph_read_base
#print axioms namedPairGraphTransition_exact

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient.HROriginalKMOriginalVGraphNamedPairs
