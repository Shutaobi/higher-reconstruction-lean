import D5GeoKMNamedNativePivot34OverlapSpecialization

/-! Horizontal generator reads of the existing universal A3/A4 ratio
transition. Nothing is defined by the desired commutative square. The
p slot is unchanged and reads ℓ₂p₄ on the fourth chart, and the q slot
is the one flipped slot. In particular the invertible element used here
is p₄/q₃, not the old dense chart denominator P_v. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient

open W4Universal UniversalResidual
universe u

variable (K : Type u) [Field K]

private theorem namedA34_between12 : strictBetween K (1 : Fin 5) (2 : Fin 5) = 1 := by
  change ((if (1 : Fin 5) < 0 ∧ (0 : Fin 5) < 2 then ell K 0 else 1) *
    (if (1 : Fin 5) < 1 ∧ (1 : Fin 5) < 2 then ell K 1 else 1) *
    (if (1 : Fin 5) < 2 ∧ (2 : Fin 5) < 2 then ell K 2 else 1) *
    (if (1 : Fin 5) < 3 ∧ (3 : Fin 5) < 2 then ell K 3 else 1) *
    (if (1 : Fin 5) < 4 ∧ (4 : Fin 5) < 2 then ell K 4 else 1)) = 1
  simp (disch := decide) only [if_neg, mul_one]

private theorem namedA34_between13 : strictBetween K (1 : Fin 5) (3 : Fin 5) = ell K 2 := by
  change ((if (1 : Fin 5) < 0 ∧ (0 : Fin 5) < 3 then ell K 0 else 1) *
    (if (1 : Fin 5) < 1 ∧ (1 : Fin 5) < 3 then ell K 1 else 1) *
    (if (1 : Fin 5) < 2 ∧ (2 : Fin 5) < 3 then ell K 2 else 1) *
    (if (1 : Fin 5) < 3 ∧ (3 : Fin 5) < 3 then ell K 3 else 1) *
    (if (1 : Fin 5) < 4 ∧ (4 : Fin 5) < 3 then ell K 4 else 1)) = ell K 2
  simp (disch := decide) only [if_neg, if_pos, one_mul, mul_one]

private theorem namedA34Third_slotOne :
    localizedAmbientPivotRead K 2 NamedNativeA34Slots (ratioCoordinate K NamedNativeA34Slots 1) =
      openSwitchedPivot K 2 NamedNativeA34Slots (pAt K 2) := by
  have h : (1 : Fin 4).castSucc < (2 : Fin 5) := by decide
  rw [ratioCoordinate, localizedAmbientPivotRead_on_base, ambientResidualRead_X, projectiveValueAt, if_pos h]
  change openSwitchedPivot K 2 NamedNativeA34Slots (pAt K 2 * eAtCoeff K 2 (strictBetween K 1 2)) = _
  rw [namedA34_between12, map_one, mul_one]

private theorem namedA34Fourth_slotOne :
    localizedAmbientPivotRead K 3 NamedNativeA34Slots (ratioCoordinate K NamedNativeA34Slots 1) =
      openSwitchedPivot K 3 NamedNativeA34Slots (pAt K 3 * eAtCoeff K 3 (ell K 2)) := by
  have h : (1 : Fin 4).castSucc < (3 : Fin 5) := by decide
  rw [ratioCoordinate, localizedAmbientPivotRead_on_base, ambientResidualRead_X, projectiveValueAt, if_pos h]
  change openSwitchedPivot K 3 NamedNativeA34Slots (pAt K 3 * eAtCoeff K 3 (strictBetween K 1 3)) = _
  rw [namedA34_between13]

private theorem namedA34_slotTwo_den (r : Fin 5) :
    localizedAmbientPivotRead K r NamedNativeA34Slots (ratioCoordinate K NamedNativeA34Slots 2) =
      openSwitchedPivot K r NamedNativeA34Slots (pivotSwitchDenominator K r NamedNativeA34Slots) := by
  have h : (MvPolynomial.X (2 : Fin 4) : Ambient K) = switchDenominator K NamedNativeA34Slots := by
    change _ = switchDenominator K (changingSlots (2 : Fin 5) (3 : Fin 5))
    rw [namedNativeA34_changingSlots, switchDenominator, Finset.prod_singleton]
  change localizedAmbientPivotRead K r NamedNativeA34Slots
    (ambientOpen K NamedNativeA34Slots (MvPolynomial.X (2 : Fin 4))) = _
  rw [h]
  exact localizedAmbientPivotRead_on_base K r NamedNativeA34Slots (switchDenominator K NamedNativeA34Slots)

variable [CharZero K]

private theorem namedA34_order : (2 : Fin 5) ≤ (3 : Fin 5) := by decide

def universalNamedA34Transition : UniversalNamedA34ThirdOpen K ≃+* UniversalNamedA34FourthOpen K :=
  originalSwitchedPivotTransition K 2 3 namedA34_order

theorem universalNamedA34Transition_ambient (a : AmbientOverlap K NamedNativeA34Slots) :
    universalNamedA34Transition K (localizedAmbientPivotRead K 2 NamedNativeA34Slots a) =
      localizedAmbientPivotRead K 3 NamedNativeA34Slots
        (ambientProjectiveSwitch K NamedNativeA34Slots a) := by
  change actualOverlapQuotReadEquiv K 3 NamedNativeA34Slots
    (originalGraphOverlapTransition K 2 3 namedA34_order
      ((actualOverlapQuotReadEquiv K 2 NamedNativeA34Slots).symm
        (localizedAmbientPivotRead K 2 NamedNativeA34Slots a))) = _
  rw [← actualOverlapQuotReadEquiv_mk K 2 NamedNativeA34Slots a, RingEquiv.symm_apply_apply]
  change actualOverlapQuotReadEquiv K 3 NamedNativeA34Slots
    (graphOverlapForward K 2 3 namedA34_order (Ideal.Quotient.mk (leftGraphIdeal K 2 3) a)) = _
  rw [graphOverlapForward_mk]
  exact actualOverlapQuotReadEquiv_mk K 3 NamedNativeA34Slots _

theorem universalNamedA34Transition_p :
    universalNamedA34Transition K (openSwitchedPivot K 2 NamedNativeA34Slots (pAt K 2)) =
      openSwitchedPivot K 3 NamedNativeA34Slots (pAt K 3 * eAtCoeff K 3 (ell K 2)) := by
  have hj : (1 : Fin 4) ∉ NamedNativeA34Slots := by decide
  rw [← namedA34Third_slotOne, universalNamedA34Transition_ambient, ambientProjectiveSwitch_ratio,
    switchedCoordinate, if_neg hj, namedA34Fourth_slotOne]

theorem universalNamedA34Transition_q :
    universalNamedA34Transition K (openSwitchedPivot K 2 NamedNativeA34Slots (qAt K 2)) =
      IsLocalization.Away.invSelf (S := UniversalNamedA34FourthOpen K)
        (pivotSwitchDenominator K 3 NamedNativeA34Slots) := by
  have hj : (2 : Fin 4) ∈ NamedNativeA34Slots := by decide
  have hq : localizedAmbientPivotRead K 2 NamedNativeA34Slots
      (ratioCoordinate K NamedNativeA34Slots 2) =
        openSwitchedPivot K 2 NamedNativeA34Slots (qAt K 2) :=
    (namedA34_slotTwo_den K 2).trans (congrArg (openSwitchedPivot K 2 NamedNativeA34Slots)
      (namedNativeA34_third_switch_den K))
  rw [← hq, universalNamedA34Transition_ambient, ambientProjectiveSwitch_ratio, switchedCoordinate,
    if_pos hj]
  let R := UniversalNamedA34FourthOpen K
  let d : EAt K 3 := pivotSwitchDenominator K 3 NamedNativeA34Slots
  let a : R := openSwitchedPivot K 3 NamedNativeA34Slots d
  let b : R := localizedAmbientPivotRead K 3 NamedNativeA34Slots
    (inverseRatioCoordinate K NamedNativeA34Slots 2)
  let x : R := IsLocalization.Away.invSelf (S := UniversalNamedA34FourthOpen K) d
  have hb : a * b = 1 := by
    have he := congrArg (localizedAmbientPivotRead K 3 NamedNativeA34Slots)
      (ratioCoordinate_mul_inverse K NamedNativeA34Slots (2 : Fin 4) hj)
    rw [map_mul, map_one, namedA34_slotTwo_den] at he
    exact he
  have hx : a * x = 1 :=
    IsLocalization.Away.mul_invSelf (S := UniversalNamedA34FourthOpen K) d
  change b = x
  calc
    b = 1 * b := (one_mul _).symm
    _ = (a * x) * b := by rw [hx]
    _ = x * (a * b) := by ac_rfl
    _ = x := by rw [hb, mul_one]

theorem universalNamedA34Transition_old (a : OldVChart K) :
    universalNamedA34Transition K (universalSwitchedOldBase K 2 NamedNativeA34Slots a) =
      universalSwitchedOldBase K 3 NamedNativeA34Slots a :=
  originalSwitchedPivotTransition_old K 2 3 namedA34_order a

#print axioms universalNamedA34Transition_ambient
#print axioms universalNamedA34Transition_p
#print axioms universalNamedA34Transition_q
#print axioms universalNamedA34Transition_old
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient
