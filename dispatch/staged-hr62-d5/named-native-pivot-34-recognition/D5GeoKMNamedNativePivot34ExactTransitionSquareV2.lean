import D5GeoKMNamedNativePivot34OverlapTransitionAtoms

/-! The independently defined universal residual transition and the
original native named A3/A4 transition agree as ring maps after the
actual specialization. This proof uses the two specific marks and the
old V coefficient on the *whole* adjacent overlap. It replaces neither
transition by a conjugate and inverts no dense coefficient. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient

open W4Universal UniversalResidual W4NativeSpecialization
universe u

variable (K : Type u) [Field K]

private theorem namedA34Third_hom_ext {S : Type u} [CommRing S]
    (f g : UniversalNamedA34ThirdOpen K →+* S)
    (hC : ∀ a : OldVChart K,
      f (universalSwitchedOldBase K 2 NamedNativeA34Slots a) =
        g (universalSwitchedOldBase K 2 NamedNativeA34Slots a))
    (hP : f (openSwitchedPivot K 2 NamedNativeA34Slots (pAt K 2)) =
      g (openSwitchedPivot K 2 NamedNativeA34Slots (pAt K 2)))
    (hQ : f (openSwitchedPivot K 2 NamedNativeA34Slots (qAt K 2)) =
      g (openSwitchedPivot K 2 NamedNativeA34Slots (qAt K 2))) :
    f = g := by
  apply IsLocalization.ringHom_ext
    (Submonoid.powers (pivotSwitchDenominator K 2 NamedNativeA34Slots))
  apply Ideal.Quotient.ringHom_ext
  apply MvPolynomial.ringHom_ext
  · intro a
    have h : f (openSwitchedPivot K 2 NamedNativeA34Slots (oldToResidual K 2 (oldVCoeff K a))) =
        g (openSwitchedPivot K 2 NamedNativeA34Slots (oldToResidual K 2 (oldVCoeff K a))) :=
      hC (oldVCoeff K a)
    rw [oldToResidual_C] at h
    exact h
  · intro j
    cases j
    · exact hP
    · exact hQ

variable {K} (c : K) (i : {z : K // z ^ 2 = -1})

theorem namedA34SpecializeFourth_ell2 :
    namedA34SpecializeFourth c i
      (openSwitchedPivot K 3 NamedNativeA34Slots (eAtCoeff K 3 (ell K 2))) =
        three34Coeff c i (headFactor c i 2) := by
  rw [namedA34SpecializeFourth_read, residualNative_C, nativeFourthNamedEquiv_C, w4CartanNative_ell]
  rfl

theorem namedA34SpecializeFourth_inverse :
    namedA34SpecializeFourth c i (IsLocalization.Away.invSelf (S := UniversalNamedA34FourthOpen K)
      (pivotSwitchDenominator K 3 NamedNativeA34Slots)) = three34Inv c i := by
  let d : EAt K 3 := pivotSwitchDenominator K 3 NamedNativeA34Slots
  let u : UniversalNamedA34FourthOpen K := IsLocalization.Away.invSelf (S := UniversalNamedA34FourthOpen K) d
  let a : FourthPreviousOpen c i := three34Open c i (fourthPivotP c i)
  let b : FourthPreviousOpen c i := namedA34SpecializeFourth c i u
  let x : FourthPreviousOpen c i := three34Inv c i
  have hden : namedA34SpecializeFourth c i (openSwitchedPivot K 3 NamedNativeA34Slots d) = a := by
    change namedA34SpecializeFourth c i (openSwitchedPivot K 3 NamedNativeA34Slots
      (pivotSwitchDenominator K 3 NamedNativeA34Slots)) = a
    exact (congrArg (fun y : EAt K 3 => namedA34SpecializeFourth c i
      (openSwitchedPivot K 3 NamedNativeA34Slots y)) (namedNativeA34_fourth_switch_den K)).trans
        (namedA34SpecializeFourth_p c i)
  have hb : a * b = 1 := by
    have he := congrArg (namedA34SpecializeFourth c i)
      (IsLocalization.Away.mul_invSelf (S := UniversalNamedA34FourthOpen K) d)
    rw [map_mul, map_one] at he
    change namedA34SpecializeFourth c i (openSwitchedPivot K 3 NamedNativeA34Slots d) * b = 1 at he
    rwa [hden] at he
  have hx : a * x = 1 :=
    IsLocalization.Away.mul_invSelf (S := FourthPreviousOpen c i) (fourthPivotP c i)
  change b = x
  calc
    b = 1 * b := (one_mul _).symm
    _ = (a * x) * b := by rw [hx]
    _ = x * (a * b) := by ac_rfl
    _ = x := by rw [hb, mul_one]

variable [CharZero K]

theorem namedNativeA34_transition_square :
    (namedA34SpecializeFourth c i).comp (universalNamedA34Transition K).toRingHom =
      (actual_adjacent34_overlap c i).toRingHom.comp (namedA34SpecializeThird c i) := by
  apply namedA34Third_hom_ext K
  · intro a
    change namedA34SpecializeFourth c i
      (universalNamedA34Transition K (universalSwitchedOldBase K 2 NamedNativeA34Slots a)) =
      actual_adjacent34_overlap c i (namedA34SpecializeThird c i
        (universalSwitchedOldBase K 2 NamedNativeA34Slots a))
    rw [universalNamedA34Transition_old, namedA34SpecializeFourth_old, namedA34SpecializeThird_old]
    exact ((actual_adjacent34_scalars c i (w4OldNative c i a)).1).symm
  · change namedA34SpecializeFourth c i
      (universalNamedA34Transition K (openSwitchedPivot K 2 NamedNativeA34Slots (pAt K 2))) =
      actual_adjacent34_overlap c i (namedA34SpecializeThird c i
        (openSwitchedPivot K 2 NamedNativeA34Slots (pAt K 2)))
    rw [universalNamedA34Transition_p, map_mul (openSwitchedPivot K 3 NamedNativeA34Slots),
      map_mul (namedA34SpecializeFourth c i), namedA34SpecializeFourth_p, namedA34SpecializeFourth_ell2,
      namedA34SpecializeThird_p, (actual_adjacent34_coordinates c i).1]
    exact mul_comm _ _
  · change namedA34SpecializeFourth c i
      (universalNamedA34Transition K (openSwitchedPivot K 2 NamedNativeA34Slots (qAt K 2))) =
      actual_adjacent34_overlap c i (namedA34SpecializeThird c i
        (openSwitchedPivot K 2 NamedNativeA34Slots (qAt K 2)))
    rw [universalNamedA34Transition_q, namedA34SpecializeFourth_inverse, namedA34SpecializeThird_q,
      (actual_adjacent34_coordinates c i).2.1]

private theorem namedA34_invert_commuting_square {A B C D : Type u}
    [CommRing A] [CommRing B] [CommRing C] [CommRing D]
    (e : A ≃+* B) (t : C ≃+* D) (l : A →+* C) (r : B →+* D)
    (h : r.comp e.toRingHom = t.toRingHom.comp l) :
    l.comp e.symm.toRingHom = t.symm.toRingHom.comp r := by
  apply RingHom.ext
  intro z
  apply t.injective
  change t (l (e.symm z)) = t (t.symm (r z))
  rw [RingEquiv.apply_symm_apply]
  have hz : r (e (e.symm z)) = t (l (e.symm z)) :=
    DFunLike.congr_fun h (e.symm z)
  rw [RingEquiv.apply_symm_apply] at hz
  exact hz.symm

local instance namedA34SquareThirdAction : DistribMulAction (ThirdPivot c i) (ThirdPivot c i) :=
  (@Semiring.toModule (ThirdPivot c i) (Ideal.Quotient.semiring (thirdPivotIdeal c i))).toDistribMulAction
local instance namedA34SquareFourthAction : DistribMulAction (FourthPivot c i) (FourthPivot c i) :=
  (@Semiring.toModule (FourthPivot c i) (Ideal.Quotient.semiring (fourthPivotIdeal c i))).toDistribMulAction

theorem namedNativeA34_transition_square_reverse :
    (namedA34SpecializeThird c i).comp (universalNamedA34Transition K).symm.toRingHom =
      (actual_adjacent34_overlap c i).symm.toRingHom.comp (namedA34SpecializeFourth c i) :=
  namedA34_invert_commuting_square (universalNamedA34Transition K) (actual_adjacent34_overlap c i)
    (namedA34SpecializeThird c i) (namedA34SpecializeFourth c i)
    (namedNativeA34_transition_square c i)

#print axioms namedA34SpecializeFourth_ell2
#print axioms namedA34SpecializeFourth_inverse
#print axioms namedNativeA34_transition_square
#print axioms namedNativeA34_transition_square_reverse
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient
