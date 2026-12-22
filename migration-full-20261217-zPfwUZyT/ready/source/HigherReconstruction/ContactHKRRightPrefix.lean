import HigherReconstruction.ContactHKRShuffleLabels

/-! The right outer face with its unrotated suspended prefix sign.
Unlike a cyclically rotated cochain evaluation, the exponent does not
multiply by the degree of the deleted letter. Rotating the labels is
only a reindexing of the sum, and leaves this weight on the right face. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.BarAdjacent
open Finset HigherReconstruction.ContactFormal.OddLaurent
variable {k C W : Type} [Field k] [Fintype C] [DecidableEq C] [AddCommGroup W] [Module k W]

def prefixWeight {n : ℕ} (word : Fin (n+1) → C) (d : C → ℤ) (c : C) : k :=
  parity k ((∑ i : Fin (n+1), (d (word i)-1)) - (d c-1))

omit [Fintype C] [DecidableEq C] in
theorem rotate_prefix_weight {n : ℕ} (word : Fin (n+1) → C) (d : C → ℤ)
    (r : C → (Fin n → C) → W) :
    ∑ σ : Equiv.Perm (Fin (n+1)),
      parity k (∑ j : Fin n, (d (word (σ j.castSucc))-1)) • late word r σ =
    ∑ σ : Equiv.Perm (Fin (n+1)),
      early word (fun c w => prefixWeight (k:=k) word d c • r c w) σ := by
  let F := fun σ : Equiv.Perm (Fin (n+1)) =>
    parity k (∑ j : Fin n, (d (word (σ j.castSucc))-1)) • late word r σ
  change (∑ σ, F σ) = _
  rw [← Equiv.sum_comp (rotatePerm n) F]
  apply sum_congr rfl
  intro σ _
  simp only [F,rotate_cast,rotate_end,early,prefixWeight]
  have h : (∑ i : Fin (n+1), (d (word (σ i))-1)) =
      ∑ i : Fin (n+1), (d (word i)-1) :=
    Equiv.sum_comp σ (fun i => d (word i)-1)
  rw [Fin.sum_univ_succ] at h
  rw [← h,add_sub_cancel_left]

theorem weighted_scale [CharZero k] {n : ℕ} (word : Fin (n+1) → C)
    (s : C → k) (r : C → (Fin n → C) → W) (c : C) :
    weightedRest (k:=k) word (fun c w => s c • r c w) c =
      s c • weightedRest (k:=k) word r c := by
  unfold weightedRest
  by_cases hc : 0 < countColor word c
  · rw [if_pos hc,if_pos hc]
    unfold restShuffle
    by_cases H : ∃ p, word p = c
    · rw [dif_pos H,dif_pos H,permuteWords,permuteWords,← smul_sum]
      exact smul_comm _ _ _
    · rw [dif_neg H,dif_neg H,smul_zero,smul_zero]
  · rw [if_neg hc,if_neg hc,smul_zero]

theorem normalized_prefix_weight [CharZero k] {n : ℕ} (word : Fin (n+1) → C) (d : C → ℤ)
    (r : C → (Fin n → C) → W) :
    (divisor (k:=k) (countColor word))⁻¹ • (∑ σ : Equiv.Perm (Fin (n+1)),
      parity k (∑ j : Fin n, (d (word (σ j.castSucc))-1)) • late word r σ) =
      ∑ c : C, prefixWeight (k:=k) word d c • weightedRest (k:=k) word r c := by
  rw [rotate_prefix_weight,normalize_multiplicity]
  simp only [weighted_scale]

#print axioms rotate_prefix_weight
#print axioms normalized_prefix_weight
end HigherReconstruction.ContactFormal.BarAdjacent
