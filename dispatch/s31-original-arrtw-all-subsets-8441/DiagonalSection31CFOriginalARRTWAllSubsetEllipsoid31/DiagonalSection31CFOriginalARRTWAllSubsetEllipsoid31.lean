import HigherReconstruction.DiagonalSection31CFOriginalARRTWNestedOverlap31
import HigherReconstruction.DiagonalSection31CFOriginalDoubledOpenDistinct31

/-! All-subset ellipsoid coordinates of the actual ordered doubled open
configuration (ARRTW §§3.1 and 3.5). A label in the factor is a member
of precisely the retained finite subset. Positivity is proved from
the actual distinct labels, not imposed on any corner. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
open scoped BigOperators

def CF31ARRTWEllipsoid (J : Type*) [Fintype J] :=
  {w : J → ℝ × ℝ // (∑ j, (w j).1) = 0 ∧ (∑ j, (w j).2) = 0 ∧
    (∑ j, ((w j).1^2 + (w j).2^2)) = 1}

private theorem cf31ARRTWClusterResidualSum31 {J : Type*} (S : Finset J) (hS : S.Nonempty)
    (z : J → ℝ) : (∑ j ∈ S, (z j - (∑ i ∈ S, z i) / (S.card : ℝ))) = 0 := by
  have hn : (S.card : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Finset.card_pos.mpr hS)).ne'
  let N : ℝ := S.card
  let a : ℝ := (∑ i ∈ S, z i) / N
  have hna : N * a = ∑ i ∈ S, z i := by
    change N * ((∑ i ∈ S, z i) / N) = ∑ i ∈ S, z i
    rw [mul_comm N ((∑ i ∈ S, z i) / N)]
    exact div_mul_cancel₀ _ hn
  change (∑ j ∈ S, (z j - a)) = 0
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hna, sub_self]

private theorem cf31ARRTWClusterResidualSquare_pos31 {J : Type*} (S : Finset J)
    (z : J → ℝ × ℝ) (j : J) (h : z j ≠ cf31ARRTWClusterCenter31 S z) :
    0 < ((z j - cf31ARRTWClusterCenter31 S z).1)^2 +
      ((z j - cf31ARRTWClusterCenter31 S z).2)^2 := by
  let w := z j - cf31ARRTWClusterCenter31 S z
  change 0 < w.1^2 + w.2^2
  have hw : w ≠ 0 := sub_ne_zero.mpr h
  by_cases h₁ : w.1 = 0
  · have h₂ : w.2 ≠ 0 := fun e => hw (Prod.ext h₁ e)
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h₂)
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h₁) (sq_nonneg _)

theorem cf31ARRTWClusterRadius_pos31 {J : Type*} (S : Finset J) (hS : 1 < S.card)
    (z : J → ℝ × ℝ) (hz : Function.Injective z) :
    0 < cf31ARRTWClusterRadius31 S z := by
  obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp hS
  let a := cf31ARRTWClusterCenter31 S z
  have hw : ∃ j ∈ S, z j ≠ a := by
    by_cases e : z i = a
    · exact ⟨j, hj, fun e' => hij (hz (e.trans e'.symm))⟩
    · exact ⟨i, hi, e⟩
  obtain ⟨j, hj, hp⟩ := hw
  apply Real.sqrt_pos.mpr
  let s : J → ℝ := fun j => ((z j - a).1)^2 + ((z j - a).2)^2
  change 0 < ∑ x ∈ S, s x
  exact (cf31ARRTWClusterResidualSquare_pos31 S z j hp).trans_le
    (Finset.single_le_sum (s:=S) (f:=s)
      (fun j _ => add_nonneg (sq_nonneg _) (sq_nonneg _)) hj)

theorem cf31ARRTWClusterShape_moments31 {J : Type*} (S : Finset J) (hS : S.Nonempty)
    (z : J → ℝ × ℝ) (hr : 0 < cf31ARRTWClusterRadius31 S z) :
    (∑ j ∈ S, (cf31ARRTWClusterShape31 S z j).1) = 0 ∧
    (∑ j ∈ S, (cf31ARRTWClusterShape31 S z j).2) = 0 ∧
    (∑ j ∈ S, ((cf31ARRTWClusterShape31 S z j).1^2 +
      (cf31ARRTWClusterShape31 S z j).2^2)) = 1 := by
  let s := (cf31ARRTWClusterRadius31 S z)⁻¹
  let a := cf31ARRTWClusterCenter31 S z
  have e₁ : (∑ j ∈ S, ((z j).1 - a.1)) = 0 :=
    cf31ARRTWClusterResidualSum31 S hS (fun j => (z j).1)
  have e₂ : (∑ j ∈ S, ((z j).2 - a.2)) = 0 :=
    cf31ARRTWClusterResidualSum31 S hS (fun j => (z j).2)
  have hnonneg : 0 ≤ cf31ARRTWClusterMoment31 S z := by
    apply Finset.sum_nonneg
    intro j _
    exact add_nonneg (sq_nonneg _) (sq_nonneg _)
  have e₃ : s^2 * cf31ARRTWClusterMoment31 S z = 1 := by
    let r := cf31ARRTWClusterRadius31 S z
    have h : r^2 = cf31ARRTWClusterMoment31 S z := Real.sq_sqrt hnonneg
    have hsr : s*r = 1 := inv_mul_cancel₀ hr.ne'
    calc
      _ = s^2 * r^2 := congrArg (fun x : ℝ => s^2*x) h.symm
      _ = (s*r)^2 := (mul_pow _ _ _).symm
      _ = 1 := by rw [hsr, one_pow]
  refine ⟨?_, ?_, ?_⟩
  · change (∑ j ∈ S, s * ((z j).1 - a.1)) = 0
    rw [← Finset.mul_sum, e₁, mul_zero]
  · change (∑ j ∈ S, s * ((z j).2 - a.2)) = 0
    rw [← Finset.mul_sum, e₂, mul_zero]
  · calc
      _ = ∑ j ∈ S, s^2 * (((z j).1-a.1)^2 + ((z j).2-a.2)^2) := by
        apply Finset.sum_congr rfl
        intro j _
        change (s * ((z j).1-a.1))^2 + (s * ((z j).2-a.2))^2 =
            s^2 * (((z j).1-a.1)^2 + ((z j).2-a.2)^2)
        ring
      _ = s^2 * cf31ARRTWClusterMoment31 S z := (Finset.mul_sum _ _ _).symm
      _ = 1 := e₃

abbrev CF31ARRTWRetainedSubset31 (b m : ℕ) :=
  {S : Finset (CFDoubleLabels31 b m) // 1 < S.card}

def cf31ARRTWOpenEllipsoid31 {b m : ℕ} (U : CFConfPlus31 ℝ b m) :
    (S : CF31ARRTWRetainedSubset31 b m) → CF31ARRTWEllipsoid (↥S.val) := by
  intro S
  let z := cf31DoubleOpenPoint (cf31ARRTWOpenCentred U)
  let B := S.val
  have hB : B.Nonempty := Finset.card_pos.mp (lt_trans Nat.zero_lt_one S.property)
  have hr := cf31ARRTWClusterRadius_pos31 B S.property z
    (cf31DoubleOpenPoint_injective (cf31ARRTWOpenCentred U))
  have hm := cf31ARRTWClusterShape_moments31 B hB z hr
  let v := cf31ARRTWClusterShape31 B z
  refine ⟨fun j => v j.val, ?_, ?_, ?_⟩
  · change (∑ j ∈ B.attach, (v j.val).1) = 0
    exact (Finset.sum_attach B (fun j => (v j).1)).trans hm.1
  · change (∑ j ∈ B.attach, (v j.val).2) = 0
    exact (Finset.sum_attach B (fun j => (v j).2)).trans hm.2.1
  · change (∑ j ∈ B.attach, ((v j.val).1^2 + (v j.val).2^2)) = 1
    exact (Finset.sum_attach B (fun j => (v j).1^2 + (v j).2^2)).trans hm.2.2

theorem cf31ARRTWOpenEllipsoid_at31 {b m : ℕ} (U : CFConfPlus31 ℝ b m)
    (S : CF31ARRTWRetainedSubset31 b m) (j : ↥S.val) :
    (cf31ARRTWOpenEllipsoid31 U S).val j =
      cf31ARRTWClusterShape31 S.val (cf31DoubleOpenPoint (cf31ARRTWOpenCentred U)) j.val := rfl

#print axioms cf31ARRTWClusterRadius_pos31
#print axioms cf31ARRTWClusterShape_moments31
#print axioms cf31ARRTWOpenEllipsoid31
#print axioms cf31ARRTWOpenEllipsoid_at31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
