import D5GeoKMLocalizedActualGraphCut
import D5GeoKMUniversalVFrameActualPivotGraphFlip
import D5GeoKMOriginalResidualCanonicalPivotTransition

/-! The actual kernel cut in an arbitrary original v frame, on the
principal open of a named pivot, is the localization of that same
original pivot. The comparison retains its literal old coefficient
arrow and handles the actual changed projective coordinates. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalResidual
open W4Universal OriginalRatioAmbient
universe u
variable (K : Type u) [Field K] [CharZero K]

abbrev ActualOriginalVFramePivotOpen (frame : Fin 4 → Bool) (r : Fin 5) :=
  ActualGraphCut.CutAway (actualOriginalVFrameRead K frame)
    (switchDenominator K (actualOriginalVChangingSlots frame r))

def actualOriginalVFramePivotOpenRead (frame : Fin 4 → Bool) (r : Fin 5) :
    ActualOriginalVFrameCut K frame →+* ActualOriginalVFramePivotOpen K frame r :=
  algebraMap _ _

omit [CharZero K] in
theorem actualOriginalVFramePivotOpen_isLocalization (frame : Fin 4 → Bool) (r : Fin 5) :
    IsLocalization.Away (actualOriginalVFramePivotDenominator K frame r)
      (ActualOriginalVFramePivotOpen K frame r) := by
  rw [actualOriginalVFramePivotDenominator_switch]
  exact inferInstanceAs (IsLocalization.Away
    (ActualGraphCut.cutRead (actualOriginalVFrameRead K frame)
      (switchDenominator K (actualOriginalVChangingSlots frame r)))
    (ActualOriginalVFramePivotOpen K frame r))

private def originalVArbitraryCutEquiv (frame : Fin 4 → Bool) (r : Fin 5) :
    AmbientOverlap K (actualOriginalVChangingSlots frame r) ⧸
      RingHom.ker (originalVFrameDenseOnPivotOverlap K frame r) ≃+*
      ActualOriginalVFramePivotOpen K frame r :=
  ActualGraphCut.localAffineCutEquiv (actualOriginalVFrameRead K frame)
    (switchDenominator K (actualOriginalVChangingSlots frame r))
    (originalVFrameDenseOnPivotOverlap K frame r) (actualOriginalVFrame_graph_overlap_read K frame r)

private def actualOriginalVAmbientSwitchEquiv (J : Finset (Fin 4)) :
    AmbientOverlap K J ≃+* AmbientOverlap K J :=
  RingEquiv.ofRingHom (ambientProjectiveSwitch K J) (ambientProjectiveSwitch K J)
    (ambientProjectiveSwitch_twice K J) (ambientProjectiveSwitch_twice K J)

private def actualOriginalVTransportQuot (frame : Fin 4 → Bool) (r : Fin 5) :
    AmbientOverlap K (actualOriginalVChangingSlots frame r) ⧸
      RingHom.ker (originalVFrameDenseOnPivotOverlap K frame r) ≃+*
      ActualOverlapQuot K r (actualOriginalVChangingSlots frame r) :=
  ActualGraphCut.transportAffineCut (originalVFrameDenseOnPivotOverlap K frame r)
    (localizedGraphGamma K r (actualOriginalVChangingSlots frame r))
    (actualOriginalVAmbientSwitchEquiv K (actualOriginalVChangingSlots frame r)) rfl

def actualOriginalVFramePivotTransition (frame : Fin 4 → Bool) (r : Fin 5) :
    ActualOriginalVFramePivotOpen K frame r ≃+* SwitchedPivot K r (actualOriginalVChangingSlots frame r) :=
  ((originalVArbitraryCutEquiv K frame r).symm.trans (actualOriginalVTransportQuot K frame r)).trans
    (actualOverlapQuotReadEquiv K r (actualOriginalVChangingSlots frame r))

/-- The literal ambient map is the projective involution followed by
the genuine chosen pivot restriction, on all original coefficients
and polynomial variables at once. -/
theorem actualOriginalVFramePivotTransition_ambient (frame : Fin 4 → Bool) (r : Fin 5)
    (a : ResidualAmbient K) :
    actualOriginalVFramePivotTransition K frame r
        (actualOriginalVFramePivotOpenRead K frame r
          (Ideal.Quotient.mk (RingHom.ker (actualOriginalVFrameRead K frame)) a)) =
      localizedAmbientPivotRead K r (actualOriginalVChangingSlots frame r)
        (ambientProjectiveSwitch K (actualOriginalVChangingSlots frame r)
          (ambientOpen K (actualOriginalVChangingSlots frame r) a)) := by
  let J := actualOriginalVChangingSlots frame r
  let g := originalVFrameDenseOnPivotOverlap K frame r
  let e := originalVArbitraryCutEquiv K frame r
  let t := actualOriginalVTransportQuot K frame r
  let v := actualOverlapQuotReadEquiv K r J
  have he : e (Ideal.Quotient.mk (RingHom.ker g) (ambientOpen K J a)) =
      actualOriginalVFramePivotOpenRead K frame r
        (Ideal.Quotient.mk (RingHom.ker (actualOriginalVFrameRead K frame)) a) :=
    ActualGraphCut.localAffineCutEquiv_original (actualOriginalVFrameRead K frame)
      (switchDenominator K J) g (actualOriginalVFrame_graph_overlap_read K frame r) a
  have ht : t (Ideal.Quotient.mk (RingHom.ker g) (ambientOpen K J a)) =
      Ideal.Quotient.mk (RingHom.ker (localizedGraphGamma K r J))
        (ambientProjectiveSwitch K J (ambientOpen K J a)) :=
    ActualGraphCut.transportAffineCut_mk g (localizedGraphGamma K r J)
      (actualOriginalVAmbientSwitchEquiv K J) rfl (ambientOpen K J a)
  change v (t (e.symm (actualOriginalVFramePivotOpenRead K frame r
    (Ideal.Quotient.mk (RingHom.ker (actualOriginalVFrameRead K frame)) a)))) = _
  rw [← he, RingEquiv.symm_apply_apply, ht]
  exact actualOverlapQuotReadEquiv_mk K r J (ambientProjectiveSwitch K J (ambientOpen K J a))

theorem actualOriginalVFramePivotTransition_old (frame : Fin 4 → Bool) (r : Fin 5)
    (a : OldVChart K) :
    actualOriginalVFramePivotTransition K frame r
        (actualOriginalVFramePivotOpenRead K frame r
          (Ideal.Quotient.mk (RingHom.ker (actualOriginalVFrameRead K frame)) (MvPolynomial.C a))) =
      universalSwitchedOldBase K r (actualOriginalVChangingSlots frame r) a := by
  change _ = openSwitchedPivot K r (actualOriginalVChangingSlots frame r) (oldToResidual K r a)
  rw [actualOriginalVFramePivotTransition_ambient, ambientProjectiveSwitch_C,
    localizedAmbientPivotRead_on_base, ambientResidualRead_C]

#print axioms actualOriginalVFramePivotOpen_isLocalization
#print axioms actualOriginalVFramePivotTransition
#print axioms actualOriginalVFramePivotTransition_ambient
#print axioms actualOriginalVFramePivotTransition_old

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalResidual
