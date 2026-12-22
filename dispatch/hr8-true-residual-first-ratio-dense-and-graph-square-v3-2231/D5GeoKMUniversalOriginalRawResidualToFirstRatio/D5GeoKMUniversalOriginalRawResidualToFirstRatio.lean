import D5GeoKMUniversalOriginalRawResidualFirstRatioRestriction
import D5GeoKMUniversalOriginalRawMixedFrameAnchorOriented

/-! The genuine first-ratio restriction commutes with the same-side
residual coordinate moves and exact old graph reads. This proof uses
actual small C/X readback on the original projection, not a coercion
equality of nested generic MvPolynomial.map and localization maps. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth

open W4Universal UniversalResidual RawProjectiveMixedSwitch
universe u
variable (K : Type u) [Field K]

private theorem actualRawResidualToFirstRatio_inverseCoordinate (J : Finset (Fin 4))
    (j : Fin 4) (hJ : j ∈ J) :
    actualRawResidualToFirstRatio K J (inverseCoordinate (FirstUProduct K) J j) =
      inverseCoordinate (FirstRawProjectiveReciprocal K) J j := by
  let R := FirstUProduct K
  let S := FirstRawProjectiveReciprocal K
  let F := actualRawResidualToFirstRatio K J
  have h := congrArg F (coordinate_mul_inverse R J j hJ)
  change F (coordinate R J j * inverseCoordinate R J j) = F 1 at h
  rw [map_mul, map_one, actualRawResidualToFirstRatio_coordinate] at h
  have hs := coordinate_mul_inverse S J j hJ
  exact (isUnit_of_mul_eq_one _ _ hs).mul_left_cancel (h.trans hs.symm)

theorem actualRawResidualToFirstRatio_switch (J L : Finset (Fin 4)) (hL : L ⊆ J) :
    (actualRawResidualToFirstRatio K J).comp (partialSwitch (FirstUProduct K) J L) =
      (actualRawMixedResidual K J L).comp (actualRawResidualToFirstRatio K J) := by
  let R := FirstUProduct K
  let S := FirstRawProjectiveReciprocal K
  let F := actualRawResidualToFirstRatio K J
  apply IsLocalization.ringHom_ext (Submonoid.powers (denominator R J))
  apply MvPolynomial.ringHom_ext
  · intro a
    change F (partialSwitch R J L (openRead R J (MvPolynomial.C a))) =
      partialSwitch S J L (F (openRead R J (MvPolynomial.C a)))
    rw [partialSwitch_C R J L a]
    change actualRawResidualToFirstRatio K J (openRead (FirstUProduct K) J (MvPolynomial.C a)) =
      partialSwitch (FirstRawProjectiveReciprocal K) J L
        (actualRawResidualToFirstRatio K J (openRead (FirstUProduct K) J (MvPolynomial.C a)))
    rw [actualRawResidualToFirstRatio_C, partialSwitch_C]
  · intro j
    change F (partialSwitch R J L (coordinate R J j)) = partialSwitch S J L (F (coordinate R J j))
    rw [partialSwitch_coordinate R J L j, actualRawResidualToFirstRatio_coordinate, partialSwitch_coordinate S J L j]
    by_cases hj : j ∈ L
    · simp only [if_pos hj]
      exact actualRawResidualToFirstRatio_inverseCoordinate K J j (hL hj)
    · simp only [if_neg hj]
      exact actualRawResidualToFirstRatio_coordinate K J j

variable [CharZero K]

private theorem actualRawResidualToFirstRatio_u_actualC (f : Fin 4 → Bool) (J : Finset (Fin 4))
    (a : FirstUProduct K) :
    actualRawMixedUFrameDense K f J
      (actualRawResidualToFirstRatio K J (openRead (FirstUProduct K) J (MvPolynomial.C a))) =
      wholeRawSameSideDense K false f J (openRead (FirstUProduct K) J (MvPolynomial.C a)) := by
  rw [actualRawResidualToFirstRatio_C, actualRawMixedUFrameDense_original, wholeRawSameSideDense_C]
  have h : originalRawReciprocalUFrameDense K f (MvPolynomial.C (firstRawProjectiveRead K a)) =
      originalRawUFirstReciprocalRead K (firstRawProjectiveRead K a) := MvPolynomial.eval₂Hom_C _ _ _
  exact h.trans (originalRawUFirstReciprocalRead_base K a)

private theorem actualRawResidualToFirstRatio_u_actualX (f : Fin 4 → Bool) (J : Finset (Fin 4)) (j : Fin 4) :
    actualRawMixedUFrameDense K f J (actualRawResidualToFirstRatio K J (coordinate (FirstUProduct K) J j)) =
      wholeRawSameSideDense K false f J (coordinate (FirstUProduct K) J j) := by
  rw [actualRawResidualToFirstRatio_coordinate, wholeRawSameSideDense_coordinate]
  have h₁ := actualRawMixedUFrameDense_original K f J (MvPolynomial.X j)
  have h₂ : originalRawReciprocalUFrameDense K f (MvPolynomial.X j) =
      exactSixthVToOldVDenseU K (sixthActualAlternateDenseVar K (actualSixthRelativeFrameFlip f) j) :=
    MvPolynomial.eval₂Hom_X' _ _ _
  exact h₁.trans (h₂.trans (firstOriginalCommon_residual_frame K f j))

private theorem actualRawResidualToFirstRatio_v_actualC (f : Fin 4 → Bool) (J : Finset (Fin 4))
    (a : FirstUProduct K) :
    actualRawMixedVFrameDense K f J
      (actualRawResidualToFirstRatio K J (openRead (FirstUProduct K) J (MvPolynomial.C a))) =
      wholeRawSameSideDense K true f J (openRead (FirstUProduct K) J (MvPolynomial.C a)) := by
  rw [actualRawResidualToFirstRatio_C, actualRawMixedVFrameDense_C, wholeRawSameSideDense_C]
  exact originalRawVFirstReciprocalRead_base K a

private theorem actualRawResidualToFirstRatio_v_actualX (f : Fin 4 → Bool) (J : Finset (Fin 4)) (j : Fin 4) :
    actualRawMixedVFrameDense K f J (actualRawResidualToFirstRatio K J (coordinate (FirstUProduct K) J j)) =
      wholeRawSameSideDense K true f J (coordinate (FirstUProduct K) J j) := by
  rw [actualRawResidualToFirstRatio_coordinate, actualRawMixedVFrameDense_coordinate, wholeRawSameSideDense_coordinate]

theorem actualRawResidualToFirstRatio_u_dense (f : Fin 4 → Bool) (J : Finset (Fin 4)) :
    (actualRawMixedUFrameDense K f J).comp (actualRawResidualToFirstRatio K J) =
      wholeRawSameSideDense K false f J := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (denominator (FirstUProduct K) J))
  apply MvPolynomial.ringHom_ext
  · intro a
    exact actualRawResidualToFirstRatio_u_actualC K f J a
  · intro j
    exact actualRawResidualToFirstRatio_u_actualX K f J j

theorem actualRawResidualToFirstRatio_v_dense (f : Fin 4 → Bool) (J : Finset (Fin 4)) :
    (actualRawMixedVFrameDense K f J).comp (actualRawResidualToFirstRatio K J) =
      wholeRawSameSideDense K true f J := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (denominator (FirstUProduct K) J))
  apply MvPolynomial.ringHom_ext
  · intro a
    exact actualRawResidualToFirstRatio_v_actualC K f J a
  · intro j
    exact actualRawResidualToFirstRatio_v_actualX K f J j

theorem actualRawResidualToFirstRatio_same_dense (s : Bool) (f : Fin 4 → Bool) (J : Finset (Fin 4)) :
    (actualRawProjectiveFrameDense K ⟨s, f⟩ J).comp (actualRawResidualToFirstRatio K J) =
      wholeRawSameSideDense K s f J := by
  cases s
  · rw [actualRawProjectiveFrameDense_literal_u]
    exact actualRawResidualToFirstRatio_u_dense K f J
  · rw [actualRawProjectiveFrameDense_literal_v]
    exact actualRawResidualToFirstRatio_v_dense K f J

#print axioms actualRawResidualToFirstRatio_switch
#print axioms actualRawResidualToFirstRatio_same_dense

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
