import HigherReconstruction.DiagonalSection31CFOriginalARRTWActualChildGraftStep31

/-! Canonical gauge comparison on the literal retained tree. The
weighted moment-one section uses the full original leaves, not
just a count of children. Given a normalized child, the actual
inverse graft step recovers its center and its nonnegative scale
from the same parent leaf values. This is the exact roundtrip used
to match chart parameters, not a chart or smooth-atlas assumption. -/
noncomputable section
open scoped BigOperators
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

private theorem cf31ARRTWNativeMeanCardDiv31 {J : Type*} [Fintype J] [Nonempty J] (a : ℝ) :
    (∑ _j : J, a) / ((Finset.univ : Finset J).card : ℝ) = a := by
  have hn : (Fintype.card J : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (Fintype.card_pos : 0 < Fintype.card J)).ne'
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ hn

theorem cf31ARRTWOriginalGraftMomentRoundtrip31 {J : Type*} [Fintype J] [Nonempty J]
    (q : CF31ARRTWEllipsoid J) (a : ℝ × ℝ) (r : ℝ) (hr : 0 ≤ r) :
    let p : J → ℝ × ℝ := fun i => a+r • q.val i
    cf31ARRTWClusterCenter31 Finset.univ p = a ∧ cf31ARRTWClusterRadius31 Finset.univ p = r := by
  intro p
  have hc : cf31ARRTWClusterCenter31 Finset.univ p = a := by
    apply Prod.ext
    · change (∑ j : J, (a.1+r*(q.val j).1)) / ((Finset.univ : Finset J).card : ℝ) = a.1
      rw [Finset.sum_add_distrib,← Finset.mul_sum,q.property.1,mul_zero,add_zero]
      exact cf31ARRTWNativeMeanCardDiv31 (J:=J) a.1
    · change (∑ j : J, (a.2+r*(q.val j).2)) / ((Finset.univ : Finset J).card : ℝ) = a.2
      rw [Finset.sum_add_distrib,← Finset.mul_sum,q.property.2.1,mul_zero,add_zero]
      exact cf31ARRTWNativeMeanCardDiv31 (J:=J) a.2
  refine ⟨hc,?_⟩
  have e (j : J) : p j - a = r • q.val j := by
    change (a+r • q.val j)-a = _
    exact add_sub_cancel_left _ _
  have hm : cf31ARRTWClusterMoment31 Finset.univ p = r^2 := by
    unfold cf31ARRTWClusterMoment31
    rw [hc]
    calc
      _ = ∑ j : J, r^2 * ((q.val j).1^2+(q.val j).2^2) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [e j]
        change (r*(q.val j).1)^2+(r*(q.val j).2)^2 = _
        rw [mul_pow,mul_pow,mul_add]
      _ = r^2 := by rw [← Finset.mul_sum,q.property.2.2,mul_one]
  unfold cf31ARRTWClusterRadius31
  rw [hm,Real.sqrt_sq hr]

variable {b n : ℕ}

theorem cf31ARRTWActualGraftStep_roundtrip31
    (w : CF31ARRTWEllipsoidProduct31 b n) (B S : CF31ARRTWRetainedSubset31 b n)
    (hSB : S.val ⊆ B.val) (a : ℝ × ℝ) (r : ℝ) (hr : 0 ≤ r)
    (read : ∀ i : ↥S.val,
      cf31ARRTWActualChildInParent31 B S hSB w i = a+r • (w S).val i) :
    cf31ARRTWActualChildGraftStep31 w B S hSB = (a,r) := by
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (lt_trans Nat.zero_lt_one S.property)
  letI : Nonempty (↥S.val) := ⟨⟨i,hi⟩⟩
  have e := funext read
  have h := cf31ARRTWOriginalGraftMomentRoundtrip31 (w S) a r hr
  unfold cf31ARRTWActualChildGraftStep31 cf31ARRTWActualChildScale31
  rw [e]
  exact Prod.ext h.1 h.2

#print axioms cf31ARRTWOriginalGraftMomentRoundtrip31
#print axioms cf31ARRTWActualGraftStep_roundtrip31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
