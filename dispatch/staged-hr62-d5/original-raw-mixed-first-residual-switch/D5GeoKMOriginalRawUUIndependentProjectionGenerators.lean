import D5GeoKMUniversalOriginalRawUUPairSharedCover

/-! The two independently defined projections of the original raw
UU residual graph agree on every original lower coefficient, and
read the literal projective reciprocal identities. No new right
projection or dense-open surrogate is chosen. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth

open UniversalResidual RawProjectiveMixedSwitch HROriginalKMRawGraphPrincipalOpens
universe u
variable (K : Type u) [Field K] [CharZero K]

local instance rawUUOriginalProjectionAmbientRing : CommRing (FirstOriginalReciprocalRawFour K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := FirstUProduct K)
local instance rawUUOriginalProjectionPairRing (f : Fin 4 → Bool) (J : Finset (Fin 4)) :
    CommRing (WholeRawSameSideCut K false f J) :=
  Ideal.Quotient.commRing (RingHom.ker (wholeRawSameSideDense K false f J))

abbrev originalRawUUWholeX (f : Fin 4 → Bool) (j : Fin 4) : originalRawFrameRing K false f :=
  ActualGraphCut.cutRead (wholeRawSameSideBaseDense K false f) (MvPolynomial.X j)

abbrev originalRawUUWholeC (f : Fin 4 → Bool) (a : FirstUProduct K) : originalRawFrameRing K false f :=
  ActualGraphCut.cutRead (wholeRawSameSideBaseDense K false f) (MvPolynomial.C a)

variable (f g : Fin 4 → Bool) (J : Finset (Fin 4)) (h : originalVFrameDiff f g ⊆ J)

theorem originalRawUUIndependentProjection_C (a : FirstUProduct K) :
    originalRawUUPairRightRead K f g J h (originalRawUUWholeC K g a) =
      rawSameSideFstRing K false f J (originalRawUUWholeC K f a) := by
  let e := wholeRawSameSideCutTransition K false f g J h
  apply e.injective
  change e (e.symm (rawSameSideFstRing K false g J (originalRawUUWholeC K g a))) =
    e (rawSameSideFstRing K false f J (originalRawUUWholeC K f a))
  rw [RingEquiv.apply_symm_apply, rawSameSideFstRing_mk K false f J, rawSameSideFstRing_mk K false g J]
  rw [wholeRawSameSideCutTransition_mk K false f g J h, partialSwitch_C]

private theorem originalRawUUIndependentFst_transition_X (j : Fin 4) :
    wholeRawSameSideCutTransition K false f g J h (rawSameSideFstRing K false f J (originalRawUUWholeX K f j)) =
      ActualGraphCut.cutRead (wholeRawSameSideDense K false g J)
        (if j ∈ originalVFrameDiff f g then inverseCoordinate (FirstUProduct K) J j else coordinate (FirstUProduct K) J j) := by
  rw [rawSameSideFstRing_mk K false f J, wholeRawSameSideCutTransition_mk K false f g J h]
  exact congrArg (ActualGraphCut.cutRead (wholeRawSameSideDense K false g J))
    (partialSwitch_coordinate (FirstUProduct K) J (originalVFrameDiff f g) j)

theorem originalRawUUIndependentProjection_X_fixed (j : Fin 4) (hj : j ∉ originalVFrameDiff f g) :
    originalRawUUPairRightRead K f g J h (originalRawUUWholeX K g j) =
      rawSameSideFstRing K false f J (originalRawUUWholeX K f j) := by
  let e := wholeRawSameSideCutTransition K false f g J h
  apply e.injective
  change e (e.symm (rawSameSideFstRing K false g J (originalRawUUWholeX K g j))) =
    wholeRawSameSideCutTransition K false f g J h (rawSameSideFstRing K false f J (originalRawUUWholeX K f j))
  rw [RingEquiv.apply_symm_apply, originalRawUUIndependentFst_transition_X K f g J h, if_neg hj]
  exact rawSameSideFstRing_mk K false g J (MvPolynomial.X j)

theorem originalRawUUIndependentProjection_X_recip (j : Fin 4) (hj : j ∈ originalVFrameDiff f g) :
    rawSameSideFstRing K false f J (originalRawUUWholeX K f j) *
      originalRawUUPairRightRead K f g J h (originalRawUUWholeX K g j) = 1 := by
  let e := wholeRawSameSideCutTransition K false f g J h
  let c := ActualGraphCut.cutRead (wholeRawSameSideDense K false g J)
  have hu := congrArg c (coordinate_mul_inverse (FirstUProduct K) J j (h hj))
  change c (coordinate (FirstUProduct K) J j * inverseCoordinate (FirstUProduct K) J j) = c 1 at hu
  rw [map_mul, map_one] at hu
  apply e.injective
  change e (rawSameSideFstRing K false f J (originalRawUUWholeX K f j) *
    e.symm (rawSameSideFstRing K false g J (originalRawUUWholeX K g j))) = e 1
  rw [map_mul, map_one, RingEquiv.apply_symm_apply]
  change wholeRawSameSideCutTransition K false f g J h (rawSameSideFstRing K false f J (originalRawUUWholeX K f j)) *
    rawSameSideFstRing K false g J (originalRawUUWholeX K g j) = 1
  rw [originalRawUUIndependentFst_transition_X K f g J h, if_pos hj, rawSameSideFstRing_mk K false g J]
  exact (mul_comm _ _).trans hu

#print axioms originalRawUUIndependentProjection_C
#print axioms originalRawUUIndependentProjection_X_fixed
#print axioms originalRawUUIndependentProjection_X_recip

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
