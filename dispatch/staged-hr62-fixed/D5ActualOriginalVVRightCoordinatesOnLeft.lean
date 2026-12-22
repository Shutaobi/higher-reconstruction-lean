import D5ActualOriginalVVLastSwitchCoordinates

/-! Named coordinates of the right pivot, pulled into the
same actual left switched ring. They satisfy the reciprocal/product
formulas there with the same old Cartan root coefficients. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient
open W4Universal UniversalResidual
universe u
variable (K : Type u) [Field K] [CharZero K]
variable (r s : Fin 5) (h : r < s)

def originalVVRightPOnLeft : SwitchedPivot K r (changingSlots r s) :=
  (originalSwitchedPivotTransition K r s h.le).symm
    (openSwitchedPivot K s (changingSlots r s) (pAt K s))
def originalVVRightQOnLeft : SwitchedPivot K r (changingSlots r s) :=
  (originalSwitchedPivotTransition K r s h.le).symm
    (openSwitchedPivot K s (changingSlots r s) (qAt K s))
def originalVVLeftHOnOverlap : SwitchedPivot K r (changingSlots r s) :=
  openSwitchedPivot K r (changingSlots r s) (originalVVLastSwitchLeftValue K r s)

theorem originalVVLeftH_times_rightP :
    originalVVLeftHOnOverlap K r s * originalVVRightPOnLeft K r s h = 1 := by
  apply (originalSwitchedPivotTransition K r s h.le).injective
  rw [map_mul, map_one, originalVVRightPOnLeft, RingEquiv.apply_symm_apply]
  change originalVVLastSwitchTransportedH K r s h *
    openSwitchedPivot K s (changingSlots r s) (pAt K s) = 1
  exact (mul_comm _ _).trans (originalVVLastSwitch_p_inverse K r s h)

theorem originalVVRightQOnLeft_read :
    originalVVRightQOnLeft K r s h =
      originalVVLeftHOnOverlap K r s * openSwitchedPivot K r (changingSlots r s)
        (eAtCoeff K r (ell K s)) := by
  apply (originalSwitchedPivotTransition K r s h.le).injective
  rw [originalVVRightQOnLeft, RingEquiv.apply_symm_apply, map_mul]
  have c : originalSwitchedPivotTransition K r s h.le
      (openSwitchedPivot K r (changingSlots r s) (eAtCoeff K r (ell K s))) =
      openSwitchedPivot K s (changingSlots r s) (eAtCoeff K s (ell K s)) := by
    simpa only [universalSwitchedOldBase, RingHom.comp_apply, oldToResidual_C] using
      originalSwitchedPivotTransition_old K r s h.le (oldVCoeff K (ell K s))
  rw [c]
  exact originalVVLastSwitch_q_read K r s h

#print axioms originalVVLeftH_times_rightP
#print axioms originalVVRightQOnLeft_read
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient
end
