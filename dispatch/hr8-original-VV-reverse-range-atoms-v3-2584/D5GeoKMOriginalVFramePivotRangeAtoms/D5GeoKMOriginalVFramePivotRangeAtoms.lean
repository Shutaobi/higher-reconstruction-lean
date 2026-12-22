import D5GeoKMUniversalOriginalVFrameActualPivotOverlap

/-! Coordinate reads in a chosen original v pivot patch. A changed
slot is a unit there; an unchanged slot literally reads its same old
pivot variable. The opposite pivot variable is a unit on any such
principal product in which its slot occurs. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalResidual

open W4Universal OriginalRatioAmbient
universe u
variable (K : Type u) [Field K] [CharZero K]

def actualOriginalVFramePivotToRing (f : Fin 4 → Bool) (i : Fin 5) :
    ActualOriginalVFrameCut K f →+* SwitchedPivot K i (actualOriginalVChangingSlots f i) :=
  (actualOriginalVFramePivotTransition K f i).toRingHom.comp (actualOriginalVFramePivotOpenRead K f i)

def actualOriginalVFrameRatioMark (f : Fin 4 → Bool) (j : Fin 4) : ActualOriginalVFrameCut K f :=
  ActualGraphCut.cutRead (actualOriginalVFrameRead K f) (MvPolynomial.X j)

omit [CharZero K] in
private theorem actualPivotRead_openCoordinate (i : Fin 5) (J : Finset (Fin 4)) (j : Fin 4) :
    localizedAmbientPivotRead K i J (ratioCoordinate K J j) =
      openSwitchedPivot K i J (projectiveValueAt K i j) := by
  change localizedAmbientPivotRead K i J (ambientOpen K J (MvPolynomial.X j)) = _
  rw [localizedAmbientPivotRead_on_base, ambientResidualRead_X]

omit [CharZero K] in
private theorem actualPivotRead_coordinate_mul_inverse (i : Fin 5) (J : Finset (Fin 4))
    (j : Fin 4) (h : j ∈ J) :
    openSwitchedPivot K i J (projectiveValueAt K i j) *
      localizedAmbientPivotRead K i J (inverseRatioCoordinate K J j) = 1 := by
  have h₁ := congrArg (localizedAmbientPivotRead K i J) (ratioCoordinate_mul_inverse K J j h)
  rw [map_mul, actualPivotRead_openCoordinate, map_one] at h₁
  exact h₁

omit [CharZero K] in
theorem actualPivotCoordinate_unit_on_slots (i : Fin 5) (J : Finset (Fin 4)) (j : Fin 4) (h : j ∈ J) :
    IsUnit (openSwitchedPivot K i J (projectiveValueAt K i j)) :=
  isUnit_of_mul_eq_one _ _ (actualPivotRead_coordinate_mul_inverse K i J j h)

private theorem actualOriginalVFramePivotToRing_coord (f : Fin 4 → Bool) (i : Fin 5) (j : Fin 4) :
    actualOriginalVFramePivotToRing K f i (actualOriginalVFrameRatioMark K f j) =
      localizedAmbientPivotRead K i (actualOriginalVChangingSlots f i)
        (switchedCoordinate K (actualOriginalVChangingSlots f i) j) := by
  have h := actualOriginalVFramePivotTransition_ambient K f i (MvPolynomial.X j)
  change actualOriginalVFramePivotToRing K f i (actualOriginalVFrameRatioMark K f j) =
    localizedAmbientPivotRead K i (actualOriginalVChangingSlots f i)
      (ambientProjectiveSwitch K (actualOriginalVChangingSlots f i)
        (ratioCoordinate K (actualOriginalVChangingSlots f i) j)) at h
  rw [ambientProjectiveSwitch_ratio] at h
  exact h

theorem actualOriginalVFramePivotToRing_coord_unchanged (f : Fin 4 → Bool) (i : Fin 5) (j : Fin 4)
    (h : j ∉ actualOriginalVChangingSlots f i) :
    actualOriginalVFramePivotToRing K f i (actualOriginalVFrameRatioMark K f j) =
      openSwitchedPivot K i (actualOriginalVChangingSlots f i) (projectiveValueAt K i j) := by
  rw [actualOriginalVFramePivotToRing_coord, switchedCoordinate, if_neg h]
  exact actualPivotRead_openCoordinate K i (actualOriginalVChangingSlots f i) j

theorem actualOriginalVFramePivotToRing_coord_changed_unit (f : Fin 4 → Bool) (i : Fin 5) (j : Fin 4)
    (h : j ∈ actualOriginalVChangingSlots f i) :
    IsUnit (actualOriginalVFramePivotToRing K f i (actualOriginalVFrameRatioMark K f j)) := by
  rw [actualOriginalVFramePivotToRing_coord, switchedCoordinate, if_pos h]
  exact isUnit_of_mul_eq_one _ _ ((mul_comm _ _).trans (actualPivotRead_coordinate_mul_inverse K i _ j h))

#print axioms actualPivotCoordinate_unit_on_slots
#print axioms actualOriginalVFramePivotToRing_coord_unchanged
#print axioms actualOriginalVFramePivotToRing_coord_changed_unit

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalResidual
