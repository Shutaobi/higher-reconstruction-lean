import HigherReconstruction.DiagonalSection31CFOriginalARRTWActualChildGapOpen31

/-! Exact reinsertion of a labelled child in its actual parent at
every point of the canonical closure, including both zero and
positive scale. The center uses the mean over the original leaves,
with their full label multiplicities. This is only the local vector
identity needed for reconstructing nested chart coordinates. -/
noncomputable section
open scoped BigOperators
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

private theorem cf31ARRTWCenteredGap_reinsertMean31 {J : Type*} [Fintype J]
    (p q : J → ℝ × ℝ) (r : ℝ) (i : J)
    (m : (∑ j, (q j).1) = 0 ∧ (∑ j, (q j).2) = 0)
    (h : ∀ j, p i-p j = r • (q i-q j)) :
    p i = cf31ARRTWClusterCenter31 Finset.univ p + r • q i := by
  letI : Nonempty J := ⟨i⟩
  let N : ℝ := Fintype.card J
  have hn : N ≠ 0 := (Nat.cast_pos.mpr (Fintype.card_pos : 0 < Fintype.card J)).ne'
  have mul₁ :
      N * (p i).1 = (∑ j, (p j).1) + N * (r * (q i).1) := by
    have e (j : J) : (p i).1 = (p j).1 + r * ((q i).1-(q j).1) := by
      have e : (p i).1-(p j).1 = r * ((q i).1-(q j).1) := congrArg Prod.fst (h j)
      exact (sub_eq_iff_eq_add.mp e).trans (add_comm _ _)
    calc
      _ = ∑ _j : J, (p i).1 := by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      _ = ∑ j : J, ((p j).1 + r * ((q i).1-(q j).1)) :=
        Finset.sum_congr rfl (fun j _ => e j)
      _ = (∑ j, (p j).1) + r * (N * (q i).1) := by
        rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_sub_distrib,m.1,sub_zero,
          Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      _ = _ := by rw [mul_left_comm r]
  have mul₂ :
      N * (p i).2 = (∑ j, (p j).2) + N * (r * (q i).2) := by
    have e (j : J) : (p i).2 = (p j).2 + r * ((q i).2-(q j).2) := by
      have e : (p i).2-(p j).2 = r * ((q i).2-(q j).2) := congrArg Prod.snd (h j)
      exact (sub_eq_iff_eq_add.mp e).trans (add_comm _ _)
    calc
      _ = ∑ _j : J, (p i).2 := by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      _ = ∑ j : J, ((p j).2 + r * ((q i).2-(q j).2)) :=
        Finset.sum_congr rfl (fun j _ => e j)
      _ = (∑ j, (p j).2) + r * (N * (q i).2) := by
        rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_sub_distrib,m.2,sub_zero,
          Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      _ = _ := by rw [mul_left_comm r]
  apply Prod.ext
  · change (p i).1 = (∑ j, (p j).1) / ((Finset.univ : Finset J).card : ℝ) + r * (q i).1
    rw [Finset.card_univ]
    change (p i).1 = (∑ j, (p j).1) / N + r * (q i).1
    apply mul_left_cancel₀ hn
    rw [mul_add,mul_comm N (_ / N),div_mul_cancel₀ _ hn]
    exact mul₁
  · change (p i).2 = (∑ j, (p j).2) / ((Finset.univ : Finset J).card : ℝ) + r * (q i).2
    rw [Finset.card_univ]
    change (p i).2 = (∑ j, (p j).2) / N + r * (q i).2
    apply mul_left_cancel₀ hn
    rw [mul_add,mul_comm N (_ / N),div_mul_cancel₀ _ hn]
    exact mul₂

variable {b n : ℕ}

theorem cf31ARRTWActualChildReinsert31 (B S : CF31ARRTWRetainedSubset31 b n)
    (hSB : S.val ⊆ B.val) (w : CF31ARRTWEllipsoidProduct31 b n)
    (i : ↥S.val)
    (gap : ∀ j, cf31ARRTWActualChildInParent31 B S hSB w i - cf31ARRTWActualChildInParent31 B S hSB w j =
      cf31ARRTWActualChildScale31 B S hSB w • ((w S).val i-(w S).val j)) :
    cf31ARRTWActualChildInParent31 B S hSB w i =
      cf31ARRTWClusterCenter31 Finset.univ (cf31ARRTWActualChildInParent31 B S hSB w) +
        cf31ARRTWActualChildScale31 B S hSB w • (w S).val i :=
  cf31ARRTWCenteredGap_reinsertMean31 (cf31ARRTWActualChildInParent31 B S hSB w)
    (w S).val (cf31ARRTWActualChildScale31 B S hSB w) i
    ⟨(w S).property.1,(w S).property.2.1⟩ gap

#print axioms cf31ARRTWActualChildReinsert31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
