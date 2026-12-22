import HROriginalKMOriginalVGraphAmbientRead
import D5GeoKMOriginalResidualCanonicalPivotTransition
import HROriginalKMSecondPivotBands

/-!
The five original named pivots are literally five of the sixteen
graph frames.  Their affine rings and every marked localization
are identified with those same original kernel cuts, by equality
of the actual dense reads and not by a separately chosen normal form.
-/

noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient.HROriginalKMOriginalVGraphNamedFrames

open W4Universal UniversalResidual HROriginalResidualAmbientFrameSlots HROriginalSecondPivotBands
open HROriginalSecondOriginalVFrameUnion HROriginalKMOriginalVGraphAmbientRead
universe u

abbrev namedFrame (i : Fin 5) : Frame := actualOriginalVFrameOfPivot i

theorem namedFrame_difference (i j : Fin 5) :
    frameDiff (namedFrame i) (namedFrame j) = slotBand i j := by
  ext k
  simp only [frameDiff_mem, slotBand_iff]
  by_cases hi : k.castSucc < i <;> by_cases hj : k.castSucc < j <;>
    simp [namedFrame, actualOriginalVFrameOfPivot, hi, hj]

variable (K : Type u) [Field K] [CharZero K]

private theorem namedFrame_kernel (i : Fin 5) :
    RingHom.ker (actualOriginalVFrameRead K (namedFrame i)) = RingHom.ker (ambientResidualRead K i) :=
  (congrArg (fun φ => RingHom.ker φ) (actualOriginalVFrame_named_pivot K i)).trans (ambientResidual_actual_dense_kernel K i)

def namedFrameCutEquiv (i : Fin 5) : ActualOriginalVFrameCut K (namedFrame i) ≃+* EAt K i :=
  (Ideal.quotEquivOfEq (namedFrame_kernel K i)).trans
    ((ambientResidualRead K i).quotientKerEquivOfSurjective (ambientResidual_surjective K i))

theorem namedFrameCutEquiv_read (i : Fin 5) (a : Ambient K) :
    namedFrameCutEquiv K i (ActualGraphCut.cutRead (actualOriginalVFrameRead K (namedFrame i)) a) =
      ambientResidualRead K i a := by
  unfold ActualGraphCut.cutRead
  rw [namedFrameCutEquiv, RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk]
  rfl

private theorem namedFrame_localized_dense (i : Fin 5) (J : Finset (Fin 4)) :
    originalVActualFrameLocalizedRead K (namedFrame i) J = localizedGraphGamma K i J := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (switchDenominator K J))
  apply RingHom.ext
  intro a
  change originalVActualFrameLocalizedRead K (namedFrame i) J (ambientOpen K J a) =
    localizedGraphGamma K i J (ambientOpen K J a)
  calc
    _ = actualOriginalVFrameRead K (namedFrame i) a := originalVActualFrameLocalizedRead_original K (namedFrame i) J a
    _ = ambientResidualActualGamma K i a := DFunLike.congr_fun (actualOriginalVFrame_named_pivot K i) a
    _ = residualDenseSigma K i (ambientResidualRead K i a) := DFunLike.congr_fun (ambientResidual_dense_factorization K i) a
    _ = _ := by
      rw [localizedGraphGamma_factor_pivot]
      change _ = localizedResidualSigma K i J (localizedAmbientPivotRead K i J (ambientOpen K J a))
      rw [localizedAmbientPivotRead_on_base, localizedResidualSigma_read]

def namedFrameLocalizedCutEquiv (i : Fin 5) (J : Finset (Fin 4)) :
    OriginalFrameSlotOpen K (namedFrame i) J ≃+* SwitchedPivot K i J :=
  ((originalVActualFrameLocalizedCutOwnEquiv K (namedFrame i) J).symm.trans
    (Ideal.quotEquivOfEq (congrArg (fun φ => RingHom.ker φ) (namedFrame_localized_dense K i J)))).trans
    (actualOverlapQuotReadEquiv K i J)

theorem namedFrameLocalizedCutEquiv_read (i : Fin 5) (J : Finset (Fin 4)) (a : AmbientOverlap K J) :
    namedFrameLocalizedCutEquiv K i J (originalGraphLocalizedAmbientRead K (namedFrame i) J a) =
      localizedAmbientPivotRead K i J a := by
  let f := namedFrame i
  let e := originalVActualFrameLocalizedCutOwnEquiv K f J
  let k := congrArg (fun φ => RingHom.ker φ) (namedFrame_localized_dense K i J)
  change actualOverlapQuotReadEquiv K i J
      (Ideal.quotEquivOfEq k (e.symm (e (originalVActualFrameLocalizedCutMk K f J a)))) = _
  rw [RingEquiv.symm_apply_apply]
  change actualOverlapQuotReadEquiv K i J
      (Ideal.quotEquivOfEq k (Ideal.Quotient.mk (RingHom.ker (originalVActualFrameLocalizedRead K f J)) a)) = _
  rw [Ideal.quotEquivOfEq_mk, actualOverlapQuotReadEquiv_mk]

theorem namedFrameLocalizedCutEquiv_overBase (i : Fin 5) (J : Finset (Fin 4)) :
    (namedFrameLocalizedCutEquiv K i J).toRingHom.comp (originalFrameSlotRing K (namedFrame i) J) =
      (openSwitchedPivot K i J).comp (namedFrameCutEquiv K i).toRingHom := by
  apply Ideal.Quotient.ringHom_ext
  apply RingHom.ext
  intro a
  change namedFrameLocalizedCutEquiv K i J
      (originalFrameSlotRing K (namedFrame i) J (ActualGraphCut.cutRead (actualOriginalVFrameRead K (namedFrame i)) a)) =
    openSwitchedPivot K i J (namedFrameCutEquiv K i (ActualGraphCut.cutRead (actualOriginalVFrameRead K (namedFrame i)) a))
  rw [← originalGraphLocalizedAmbientRead_original, namedFrameLocalizedCutEquiv_read,
    namedFrameCutEquiv_read, localizedAmbientPivotRead_on_base]

#print axioms namedFrame_difference
#print axioms namedFrameCutEquiv_read
#print axioms namedFrameLocalizedCutEquiv_read
#print axioms namedFrameLocalizedCutEquiv_overBase

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient.HROriginalKMOriginalVGraphNamedFrames
