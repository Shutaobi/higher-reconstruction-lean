import D5GeoKMUniversalOriginalRawMixedFrameDenseReads

/-! Actual mixed raw u/v and residual-frame overlap: after localizing the
same ambient at the literal product of changed residual coordinates, the
two switch orders give the same old dense evaluation. Consequently they
transport the same actual kernel, before Cartan specialization or
completion. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth

open W4Universal UniversalResidual RawProjectiveMixedSwitch
universe u
private theorem mixedCoefficientLift_read_comp (R : Type u) [CommRing R]
    (alpha : R →+* R) (J : Finset (Fin 4)) :
    (coefficientChange R alpha J).comp (openRead R J) =
      (openRead R J).comp (MvPolynomial.map alpha) := by
  apply MvPolynomial.ringHom_ext
  · intro a
    change coefficientChange R alpha J (openRead R J (MvPolynomial.C a)) =
      openRead R J (MvPolynomial.map alpha (MvPolynomial.C a))
    rw [MvPolynomial.map_C]
    exact coefficientChange_C R alpha J a
  · intro j
    change coefficientChange R alpha J (coordinate R J j) =
      openRead R J (MvPolynomial.map alpha (MvPolynomial.X j))
    rw [MvPolynomial.map_X]
    exact coefficientChange_coordinate R alpha J j

variable (K : Type u) [Field K] [CharZero K]

local instance actualRawMixedDenseOriginalRing : CommRing (FirstRawReciprocalFourAmbient K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := FirstRawProjectiveReciprocal K)

private theorem actualRawMixedFirst_preserves_original_read (J : Finset (Fin 4)) :
    (actualRawMixedFirst K J).comp (openRead (FirstRawProjectiveReciprocal K) J) =
      (openRead (FirstRawProjectiveReciprocal K) J).comp (firstRawReciprocalFourFlip K) :=
  mixedCoefficientLift_read_comp (FirstRawProjectiveReciprocal K) (firstRawProjectiveFlip K) J

theorem actualRawMixedFirst_same_dense_read (frame : Fin 4 → Bool) (J : Finset (Fin 4)) :
    (actualRawMixedVFrameDense K frame J).comp (actualRawMixedFirst K J) = actualRawMixedUFrameDense K frame J := by
  let R := FirstRawProjectiveReciprocal K
  apply IsLocalization.ringHom_ext (Submonoid.powers (denominator R J))
  apply RingHom.ext
  intro a
  change actualRawMixedVFrameDense K frame J (actualRawMixedFirst K J (openRead R J a)) =
    actualRawMixedUFrameDense K frame J (openRead R J a)
  have h := DFunLike.congr_fun (actualRawMixedFirst_preserves_original_read K J) a
  change actualRawMixedFirst K J (openRead R J a) = openRead R J (firstRawReciprocalFourFlip K a) at h
  rw [h, actualRawMixedVFrameDense_original, actualRawMixedUFrameDense_original]
  exact DFunLike.congr_fun (originalRawReciprocalFourFrame_same_read K frame) a

private theorem actualRawMixedVFrameDense_inverse (f g : Fin 4 → Bool) (J : Finset (Fin 4)) (j : Fin 4)
    (h : j ∈ originalVFrameDiff f g) (hJ : j ∈ J) :
    actualRawMixedVFrameDense K g J (inverseCoordinate (FirstRawProjectiveReciprocal K) J j) =
      exactOldVDenseURead K (actualOriginalVFrameVar K f j) := by
  let R := FirstRawProjectiveReciprocal K
  let x := exactOldVDenseURead K (actualOriginalVFrameVar K f j)
  let y := exactOldVDenseURead K (actualOriginalVFrameVar K g j)
  let z := actualRawMixedVFrameDense K g J (inverseCoordinate R J j)
  have hx : x * y = 1 := by
    have h' := congrArg (exactOldVDenseURead K) (originalVArbitraryFrame_flip K f g j h)
    change exactOldVDenseURead K (actualOriginalVFrameVar K f j * actualOriginalVFrameVar K g j) =
      exactOldVDenseURead K 1 at h'
    rw [map_mul, map_one] at h'
    exact h'
  have hz : y * z = 1 := by
    have h' := congrArg (actualRawMixedVFrameDense K g J) (coordinate_mul_inverse R J j hJ)
    change actualRawMixedVFrameDense K g J (coordinate R J j * inverseCoordinate R J j) =
      actualRawMixedVFrameDense K g J 1 at h'
    rw [map_mul, map_one, actualRawMixedVFrameDense_coordinate] at h'
    exact h'
  change z = x
  calc
    _ = (x * y) * z := by rw [hx, one_mul]
    _ = x * (y * z) := mul_assoc _ _ _
    _ = _ := by rw [hz, mul_one]

theorem actualRawMixedVResidual_same_dense_read (f g : Fin 4 → Bool) (J : Finset (Fin 4))
    (hL : originalVFrameDiff f g ⊆ J) :
    (actualRawMixedVFrameDense K g J).comp (actualRawMixedResidual K J (originalVFrameDiff f g)) =
      actualRawMixedVFrameDense K f J := by
  let R := FirstRawProjectiveReciprocal K
  let L := originalVFrameDiff f g
  apply IsLocalization.ringHom_ext (Submonoid.powers (denominator R J))
  apply MvPolynomial.ringHom_ext
  · intro a
    change actualRawMixedVFrameDense K g J (actualRawMixedResidual K J L (openRead R J (MvPolynomial.C a))) =
      actualRawMixedVFrameDense K f J (openRead R J (MvPolynomial.C a))
    rw [actualRawMixedResidual_original_coeff, actualRawMixedVFrameDense_C, actualRawMixedVFrameDense_C]
  · intro j
    change actualRawMixedVFrameDense K g J (partialSwitch R J L (coordinate R J j)) =
      actualRawMixedVFrameDense K f J (coordinate R J j)
    rw [partialSwitch_coordinate, actualRawMixedVFrameDense_coordinate]
    by_cases hj : j ∈ L
    · rw [if_pos hj]
      exact actualRawMixedVFrameDense_inverse K f g J j hj (hL hj)
    · rw [if_neg hj, actualRawMixedVFrameDense_coordinate]
      exact congrArg (exactOldVDenseURead K) (originalVArbitraryFrame_fixed K f g j hj).symm

theorem actualRawMixedFirstResidual_same_dense_read (f g : Fin 4 → Bool) (J : Finset (Fin 4))
    (hL : originalVFrameDiff f g ⊆ J) :
    (actualRawMixedVFrameDense K g J).comp
      ((actualRawMixedFirst K J).comp (actualRawMixedResidual K J (originalVFrameDiff f g))) =
        actualRawMixedUFrameDense K f J := by
  let L := originalVFrameDiff f g
  have hc : (actualRawMixedFirst K J).comp (actualRawMixedResidual K J L) =
      (actualRawMixedResidual K J L).comp (actualRawMixedFirst K J) :=
    actualRawMixedFirstResidual_commute K J L hL
  rw [hc]
  change ((actualRawMixedVFrameDense K g J).comp (actualRawMixedResidual K J L)).comp (actualRawMixedFirst K J) =
    actualRawMixedUFrameDense K f J
  rw [actualRawMixedVResidual_same_dense_read K f g J hL, actualRawMixedFirst_same_dense_read]

theorem actualRawMixedFirstResidual_same_kernel (f g : Fin 4 → Bool) (J : Finset (Fin 4))
    (hL : originalVFrameDiff f g ⊆ J) :
    Ideal.comap ((actualRawMixedFirst K J).comp (actualRawMixedResidual K J (originalVFrameDiff f g)))
        (RingHom.ker (actualRawMixedVFrameDense K g J)) = RingHom.ker (actualRawMixedUFrameDense K f J) := by
  rw [RingHom.comap_ker, actualRawMixedFirstResidual_same_dense_read K f g J hL]

#print axioms actualRawMixedFirst_same_dense_read
#print axioms actualRawMixedVResidual_same_dense_read
#print axioms actualRawMixedFirstResidual_same_dense_read
#print axioms actualRawMixedFirstResidual_same_kernel

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
