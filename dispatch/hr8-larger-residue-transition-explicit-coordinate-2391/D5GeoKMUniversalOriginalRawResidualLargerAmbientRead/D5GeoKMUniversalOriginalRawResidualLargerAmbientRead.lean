import D5GeoKMRawProjectiveResidualRefinementMixed

/-! Actual coordinate reads for arbitrary residual enlargement of a
mixed original projective frame. Checking C and X separately avoids
unfolding the entire nested Ore localization hom at once. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth

open UniversalResidual RawProjectiveMixedSwitch
universe u
variable (K : Type u) [Field K]

local instance largerActualResidualCoefficientRing : CommRing (FirstRawProjectiveReciprocal K) :=
  inferInstanceAs (CommRing (Localization.Away (firstFullWireRatio K)))

private theorem originalRawProjectiveTransition_C (a b : RawOriginalProjectiveFrame) (J : Finset (Fin 4))
    (x : FirstRawProjectiveReciprocal K) :
    actualRawProjectiveFrameTransition K a b J (openRead (FirstRawProjectiveReciprocal K) J (MvPolynomial.C x)) =
      openRead (FirstRawProjectiveReciprocal K) J
        (MvPolynomial.C (if a.firstV ≠ b.firstV then firstRawProjectiveFlip K x else x)) := by
  let R := FirstRawProjectiveReciprocal K
  let α := firstRawProjectiveFlip K
  let L := originalVFrameDiff a.residual b.residual
  change coefficientToggle R α J (decide (a.firstV ≠ b.firstV))
    (partialSwitch R J L (openRead R J (MvPolynomial.C x))) =
      openRead R J (MvPolynomial.C (if a.firstV ≠ b.firstV then α x else x))
  rw [partialSwitch_C]
  by_cases h : a.firstV ≠ b.firstV
  · have ht : decide (a.firstV ≠ b.firstV) = true := by simp [h]
    rw [ht, if_pos h]
    exact coefficientChange_C R α J x
  · simp [coefficientToggle, h]

private theorem originalRawProjectiveTransition_X (a b : RawOriginalProjectiveFrame) (J : Finset (Fin 4))
    (hL : originalVFrameDiff a.residual b.residual ⊆ J) (j : Fin 4) :
    actualRawProjectiveFrameTransition K a b J (coordinate (FirstRawProjectiveReciprocal K) J j) =
      if j ∈ originalVFrameDiff a.residual b.residual then inverseCoordinate (FirstRawProjectiveReciprocal K) J j
      else coordinate (FirstRawProjectiveReciprocal K) J j := by
  let R := FirstRawProjectiveReciprocal K
  let α := firstRawProjectiveFlip K
  let L := originalVFrameDiff a.residual b.residual
  change coefficientToggle R α J (decide (a.firstV ≠ b.firstV)) (partialSwitch R J L (coordinate R J j)) =
    if j ∈ L then inverseCoordinate R J j else coordinate R J j
  rw [partialSwitch_coordinate]
  by_cases h : a.firstV ≠ b.firstV
  · have ht : decide (a.firstV ≠ b.firstV) = true := by simp [h]
    rw [ht]
    by_cases hj : j ∈ L
    · simp only [if_pos hj]
      exact coefficientChange_inverseCoordinate R α J j (hL hj)
    · simp only [if_neg hj]
      exact coefficientChange_coordinate R α J j
  · simp [coefficientToggle, h]

private theorem originalRawResidualLarger_inv (J J' : Finset (Fin 4)) (h : J ⊆ J') (j : Fin 4) (hj : j ∈ J) :
    residualRefinement (FirstRawProjectiveReciprocal K) J J' h (inverseCoordinate (FirstRawProjectiveReciprocal K) J j) =
      inverseCoordinate (FirstRawProjectiveReciprocal K) J' j := by
  let R := FirstRawProjectiveReciprocal K
  let F := residualRefinement R J J' h
  have he := congrArg F (coordinate_mul_inverse R J j hj)
  change F (coordinate R J j * inverseCoordinate R J j) = F 1 at he
  rw [map_mul, map_one, residualRefinement_coordinate] at he
  have h' := coordinate_mul_inverse R J' j (h hj)
  exact (isUnit_of_mul_eq_one _ _ h').mul_left_cancel (he.trans h'.symm)

theorem actualRawResidualLarger_mixed_transition (a b : RawOriginalProjectiveFrame)
    (J J' : Finset (Fin 4)) (h : J ⊆ J') (hL : originalVFrameDiff a.residual b.residual ⊆ J) :
    (residualRefinement (FirstRawProjectiveReciprocal K) J J' h).comp (actualRawProjectiveFrameTransition K a b J) =
      (actualRawProjectiveFrameTransition K a b J').comp (residualRefinement (FirstRawProjectiveReciprocal K) J J' h) := by
  let R := FirstRawProjectiveReciprocal K
  have hL' : originalVFrameDiff a.residual b.residual ⊆ J' := fun _ hj => h (hL hj)
  apply IsLocalization.ringHom_ext (Submonoid.powers (denominator R J))
  apply MvPolynomial.ringHom_ext
  · intro x
    change residualRefinement R J J' h (actualRawProjectiveFrameTransition K a b J (openRead R J (MvPolynomial.C x))) =
      actualRawProjectiveFrameTransition K a b J' (residualRefinement R J J' h (openRead R J (MvPolynomial.C x)))
    rw [originalRawProjectiveTransition_C K a b J, residualRefinement_read, residualRefinement_read,
      originalRawProjectiveTransition_C K a b J']
  · intro j
    change residualRefinement R J J' h (actualRawProjectiveFrameTransition K a b J (coordinate R J j)) =
      actualRawProjectiveFrameTransition K a b J' (residualRefinement R J J' h (coordinate R J j))
    rw [originalRawProjectiveTransition_X K a b J hL, residualRefinement_coordinate,
      originalRawProjectiveTransition_X K a b J' hL']
    by_cases hj : j ∈ originalVFrameDiff a.residual b.residual
    · simp only [if_pos hj]
      exact originalRawResidualLarger_inv K J J' h j (hL hj)
    · simp only [if_neg hj]
      exact residualRefinement_coordinate (FirstRawProjectiveReciprocal K) J J' h j

#print axioms actualRawResidualLarger_mixed_transition

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
