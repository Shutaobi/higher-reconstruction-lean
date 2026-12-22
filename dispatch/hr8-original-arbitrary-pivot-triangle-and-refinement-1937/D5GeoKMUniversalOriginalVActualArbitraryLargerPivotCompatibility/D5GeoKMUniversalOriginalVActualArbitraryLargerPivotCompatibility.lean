import D5GeoKMUniversalOriginalVActualArbitraryCommonCutReadback
import D5GeoKMUniversalOriginalVFrameActualPivotOverlap

/-! Restrict the actual arbitrary original v-frame to any larger
specified common principal open. The genuine named-pivot transition
agrees with the earlier two-frame map after the literal restrictions,
including the polynomial coordinates and both old coefficient maps. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalResidual
open W4Universal OriginalRatioAmbient
universe u
variable (K : Type u) [Field K]

abbrev ActualOriginalVFrameLargerCut (frame : Fin 4 → Bool) (J : Finset (Fin 4)) :=
  ActualGraphCut.CutAway (actualOriginalVFrameRead K frame) (switchDenominator K J)

def actualOriginalVFrameLargerCutRead (frame : Fin 4 → Bool) (J : Finset (Fin 4)) :
    ActualOriginalVFrameCut K frame →+* ActualOriginalVFrameLargerCut K frame J :=
  algebraMap _ _

private theorem actualOriginalVFrameRefinement_denominator_unit (frame : Fin 4 → Bool)
    (L J : Finset (Fin 4)) (h : L ⊆ J) :
    IsUnit (actualOriginalVFrameLargerCutRead K frame J
      (ActualGraphCut.cutRead (actualOriginalVFrameRead K frame) (switchDenominator K L))) := by
  let q := ActualGraphCut.cutRead (actualOriginalVFrameRead K frame)
  have hh : switchDenominator K L ∣ switchDenominator K J :=
    Finset.prod_dvd_prod_of_subset L J (fun k => (MvPolynomial.X k : Ambient K)) h
  exact IsLocalization.Away.isUnit_of_dvd (S := ActualOriginalVFrameLargerCut K frame J)
    (q (switchDenominator K J)) (map_dvd q hh)

def actualOriginalVFrameLargerCutRefinement (frame : Fin 4 → Bool)
    (L J : Finset (Fin 4)) (h : L ⊆ J) :
    ActualOriginalVFrameLargerCut K frame L →+* ActualOriginalVFrameLargerCut K frame J :=
  IsLocalization.Away.lift (S := ActualOriginalVFrameLargerCut K frame L)
    (g := actualOriginalVFrameLargerCutRead K frame J)
    (ActualGraphCut.cutRead (actualOriginalVFrameRead K frame) (switchDenominator K L))
    (actualOriginalVFrameRefinement_denominator_unit K frame L J h)

theorem actualOriginalVFrameLargerCutRefinement_read (frame : Fin 4 → Bool)
    (L J : Finset (Fin 4)) (h : L ⊆ J) (x : ActualOriginalVFrameCut K frame) :
    actualOriginalVFrameLargerCutRefinement K frame L J h
      (actualOriginalVFrameLargerCutRead K frame L x) = actualOriginalVFrameLargerCutRead K frame J x :=
  IsLocalization.Away.lift_eq (S := ActualOriginalVFrameLargerCut K frame L)
    (g := actualOriginalVFrameLargerCutRead K frame J)
    (ActualGraphCut.cutRead (actualOriginalVFrameRead K frame) (switchDenominator K L))
    (actualOriginalVFrameRefinement_denominator_unit K frame L J h) x

variable [CharZero K]

def actualOriginalVNamedPivotRefinement (r : Fin 5) (L J : Finset (Fin 4)) (h : L ⊆ J) :
    SwitchedPivot K r L →+* SwitchedPivot K r J :=
  (actualOverlapQuotReadEquiv K r J).toRingHom.comp
    ((actualGraphOverlapRefinement K r L J h).comp (actualOverlapQuotReadEquiv K r L).symm.toRingHom)

theorem actualOriginalVNamedPivotRefinement_ambient (r : Fin 5) (L J : Finset (Fin 4)) (h : L ⊆ J)
    (x : AmbientOverlap K L) :
    actualOriginalVNamedPivotRefinement K r L J h (localizedAmbientPivotRead K r L x) =
      localizedAmbientPivotRead K r J (ambientOverlapRefinement K L J h x) := by
  change actualOverlapQuotReadEquiv K r J (actualGraphOverlapRefinement K r L J h
    ((actualOverlapQuotReadEquiv K r L).symm (localizedAmbientPivotRead K r L x))) = _
  rw [← actualOverlapQuotReadEquiv_mk K r L x, RingEquiv.symm_apply_apply]
  change actualOverlapQuotReadEquiv K r J (actualGraphOverlapRefinement K r L J h (commonOverlapMk K r L x)) = _
  rw [actualGraphOverlapRefinement_mk]
  exact actualOverlapQuotReadEquiv_mk K r J (ambientOverlapRefinement K L J h x)

def actualOriginalVFrameLargerPivotTransition (frame : Fin 4 → Bool) (r : Fin 5)
    (J : Finset (Fin 4)) (hL : actualOriginalVChangingSlots frame r ⊆ J) :
    ActualOriginalVFrameLargerCut K frame J ≃+* SwitchedPivot K r J :=
  ((originalVArbitraryCommonCut_equiv_own_localization K frame r J hL).symm.trans
    (originalVArbitraryCommonToPivot K frame r J hL)).trans (actualOverlapQuotReadEquiv K r J)

theorem actualOriginalVFrameLargerPivotTransition_ambient (frame : Fin 4 → Bool) (r : Fin 5)
    (J : Finset (Fin 4)) (hL : actualOriginalVChangingSlots frame r ⊆ J) (x : Ambient K) :
    actualOriginalVFrameLargerPivotTransition K frame r J hL
        (actualOriginalVFrameLargerCutRead K frame J
          (Ideal.Quotient.mk (RingHom.ker (actualOriginalVFrameRead K frame)) x)) =
      localizedAmbientPivotRead K r J
        (partialAmbientSwitch K J (actualOriginalVChangingSlots frame r) (ambientOpen K J x)) := by
  let L := actualOriginalVChangingSlots frame r
  let G := originalVArbitraryCommonDense K frame r J
  let e := originalVArbitraryCommonCut_equiv_own_localization K frame r J hL
  let u := originalVArbitraryCommonToPivot K frame r J hL
  let v := actualOverlapQuotReadEquiv K r J
  have he := originalVArbitraryCommonCut_reads_own_mk K frame r J hL x
  have hu : u (Ideal.Quotient.mk (RingHom.ker G) (ambientOpen K J x)) =
      Ideal.Quotient.mk (RingHom.ker (localizedGraphGamma K r J))
        (partialAmbientSwitch K J L (ambientOpen K J x)) :=
    ActualGraphCut.transportAffineCut_mk G (localizedGraphGamma K r J)
      (originalPartialAmbientSwitchEquiv K J L hL) rfl (ambientOpen K J x)
  change v (u (e.symm (actualOriginalVFrameLargerCutRead K frame J
    (Ideal.Quotient.mk (RingHom.ker (actualOriginalVFrameRead K frame)) x)))) = _
  change e (Ideal.Quotient.mk (RingHom.ker G) (ambientOpen K J x)) =
    actualOriginalVFrameLargerCutRead K frame J
      (Ideal.Quotient.mk (RingHom.ker (actualOriginalVFrameRead K frame)) x) at he
  rw [← he, RingEquiv.symm_apply_apply, hu]
  exact actualOverlapQuotReadEquiv_mk K r J (partialAmbientSwitch K J L (ambientOpen K J x))

theorem actualOriginalVFrameLargerPivotTransition_refines (frame : Fin 4 → Bool) (r : Fin 5)
    (J : Finset (Fin 4)) (hL : actualOriginalVChangingSlots frame r ⊆ J) :
    (actualOriginalVFrameLargerPivotTransition K frame r J hL).toRingHom.comp
        (actualOriginalVFrameLargerCutRefinement K frame (actualOriginalVChangingSlots frame r) J hL) =
      (actualOriginalVNamedPivotRefinement K r (actualOriginalVChangingSlots frame r) J hL).comp
        (actualOriginalVFramePivotTransition K frame r).toRingHom := by
  let L := actualOriginalVChangingSlots frame r
  let f := actualOriginalVFrameRead K frame
  let q := Ideal.Quotient.mk (RingHom.ker f)
  apply IsLocalization.ringHom_ext (Submonoid.powers (ActualGraphCut.cutRead f (switchDenominator K L)))
  apply Ideal.Quotient.ringHom_ext
  apply RingHom.ext
  intro x
  change actualOriginalVFrameLargerPivotTransition K frame r J hL
      (actualOriginalVFrameLargerCutRefinement K frame L J hL (actualOriginalVFrameLargerCutRead K frame L (q x))) =
    actualOriginalVNamedPivotRefinement K r L J hL (actualOriginalVFramePivotTransition K frame r
      (actualOriginalVFramePivotOpenRead K frame r (q x)))
  rw [actualOriginalVFrameLargerCutRefinement_read, actualOriginalVFrameLargerPivotTransition_ambient,
    actualOriginalVFramePivotTransition_ambient, actualOriginalVNamedPivotRefinement_ambient]
  have h := DFunLike.congr_fun (ambientOverlapRefinement_switch K L J L hL (fun _ hz => hz))
    (ambientOpen K L x)
  change ambientOverlapRefinement K L J hL (partialAmbientSwitch K L L (ambientOpen K L x)) =
    partialAmbientSwitch K J L (ambientOverlapRefinement K L J hL (ambientOpen K L x)) at h
  rw [partialAmbientSwitch_whole, ambientOverlapRefinement_read] at h
  exact congrArg (localizedAmbientPivotRead K r J) h.symm

#print axioms actualOriginalVFrameLargerCutRefinement_read
#print axioms actualOriginalVNamedPivotRefinement_ambient
#print axioms actualOriginalVFrameLargerPivotTransition_ambient
#print axioms actualOriginalVFrameLargerPivotTransition_refines

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalResidual
