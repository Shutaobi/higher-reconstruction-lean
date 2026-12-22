import D5GeoKMUniversalOriginalVFrameActualPivotOverlap

/-! The original standard V frame selected by a native pivot has
empty switch set. Its existing graph transition therefore reads the
literal old generators without inverting an additional variable. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalResidual
open W4Universal OriginalRatioAmbient
universe u
variable (K : Type u) [Field K]

theorem actualCanonicalVFrame_no_switch (r : Fin 5) :
    actualOriginalVChangingSlots (actualOriginalVFrameOfPivot r) r = ∅ := by
  ext j
  rw [actualOriginalVChangingSlots_mem]
  simp

private theorem actualCanonicalVFrame_den_unit (r : Fin 5) :
    IsUnit ((RingHom.id (EAt K r))
      (pivotSwitchDenominator K r (actualOriginalVChangingSlots (actualOriginalVFrameOfPivot r) r))) := by
  simpa only [RingHom.id_apply, pivotSwitchDenominator, actualCanonicalVFrame_no_switch,
    switchDenominator, Finset.prod_empty, map_one] using (isUnit_one : IsUnit (1 : EAt K r))

def actualCanonicalVSwitchCollapse (r : Fin 5) :
    SwitchedPivot K r (actualOriginalVChangingSlots (actualOriginalVFrameOfPivot r) r) →+* EAt K r :=
  IsLocalization.Away.lift (g := RingHom.id (EAt K r)) _ (actualCanonicalVFrame_den_unit K r)

theorem actualCanonicalVSwitchCollapse_read (r : Fin 5) (a : EAt K r) :
    actualCanonicalVSwitchCollapse K r
      (openSwitchedPivot K r (actualOriginalVChangingSlots (actualOriginalVFrameOfPivot r) r) a) = a :=
  IsLocalization.Away.lift_eq
    (S := SwitchedPivot K r (actualOriginalVChangingSlots (actualOriginalVFrameOfPivot r) r))
    (g := RingHom.id (EAt K r)) _ (actualCanonicalVFrame_den_unit K r) a

variable [CharZero K]

def actualCanonicalVFrameToPivotRead (r : Fin 5) :
    ActualOriginalVFrameCut K (actualOriginalVFrameOfPivot r) →+* EAt K r :=
  (actualCanonicalVSwitchCollapse K r).comp
    ((actualOriginalVFramePivotTransition K (actualOriginalVFrameOfPivot r) r).toRingHom.comp
      (actualOriginalVFramePivotOpenRead K (actualOriginalVFrameOfPivot r) r))

theorem actualCanonicalVFrameToPivotRead_C (r : Fin 5) (a : OldVChart K) :
    actualCanonicalVFrameToPivotRead K r
      (Ideal.Quotient.mk (RingHom.ker (actualOriginalVFrameRead K (actualOriginalVFrameOfPivot r)))
        (MvPolynomial.C a)) = oldToResidual K r a := by
  unfold actualCanonicalVFrameToPivotRead
  simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
    actualOriginalVFramePivotTransition_old, universalSwitchedOldBase, actualCanonicalVSwitchCollapse_read]

theorem actualCanonicalVFrameToPivotRead_X (r : Fin 5) (j : Fin 4) :
    actualCanonicalVFrameToPivotRead K r
      (Ideal.Quotient.mk (RingHom.ker (actualOriginalVFrameRead K (actualOriginalVFrameOfPivot r)))
        (MvPolynomial.X j)) = projectiveValueAt K r j := by
  let J := actualOriginalVChangingSlots (actualOriginalVFrameOfPivot r) r
  have hj : j ∉ J := by simp [J, actualCanonicalVFrame_no_switch]
  change actualCanonicalVSwitchCollapse K r
    (actualOriginalVFramePivotTransition K (actualOriginalVFrameOfPivot r) r
      (actualOriginalVFramePivotOpenRead K (actualOriginalVFrameOfPivot r) r
        (Ideal.Quotient.mk (RingHom.ker (actualOriginalVFrameRead K (actualOriginalVFrameOfPivot r)))
          (MvPolynomial.X j)))) = _
  rw [actualOriginalVFramePivotTransition_ambient]
  change actualCanonicalVSwitchCollapse K r
    (localizedAmbientPivotRead K r J (ambientProjectiveSwitch K J (ratioCoordinate K J j))) = _
  rw [ambientProjectiveSwitch_ratio, switchedCoordinate, if_neg hj]
  change actualCanonicalVSwitchCollapse K r
    (localizedAmbientPivotRead K r J (ambientOpen K J (MvPolynomial.X j))) = _
  rw [localizedAmbientPivotRead_on_base]
  change actualCanonicalVSwitchCollapse K r
    (openSwitchedPivot K r (actualOriginalVChangingSlots (actualOriginalVFrameOfPivot r) r)
      (ambientResidualRead K r (MvPolynomial.X j))) = _
  rw [actualCanonicalVSwitchCollapse_read, ambientResidualRead_X]

#print axioms actualCanonicalVFrame_no_switch
#print axioms actualCanonicalVSwitchCollapse_read
#print axioms actualCanonicalVFrameToPivotRead_C
#print axioms actualCanonicalVFrameToPivotRead_X
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalResidual
end
