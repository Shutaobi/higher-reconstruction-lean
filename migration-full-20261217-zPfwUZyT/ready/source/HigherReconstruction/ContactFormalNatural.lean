import HigherReconstruction.ContactFormalArtin

/-! Contact endpoint operators commute with truncation by coefficientwise
uniqueness. This also supplies compatibility of the unit representatives. -/

noncomputable section
namespace HigherReconstruction.ContactFormal
open Finset Finset.Nat
open HigherReconstruction.Moser.FormalFlow

variable {k V W : Type*} [Field k] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

theorem backward_natural (f : V →ₗ[k] W) (A : ℕ → Module.End k V) (B : ℕ → Module.End k W)
    (h : ∀ n x, f (A n x) = B n (f x)) :
    ∀ n x, f (backward A n x) = backward B n (f x) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => intro x; simp [backward]
    | succ n =>
      intro x
      rw [backward_succ_apply, backward_succ_apply, map_smul, map_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      rw [map_neg, ih j.val j.isLt, h]

theorem endAt_natural (f : V →ₗ[k] W) (A : ℕ → Module.End k V) (B : ℕ → Module.End k W)
    (h : ∀ n x, f (A n x) = B n (f x)) (m n : ℕ)
    (ha : ∀ i, m < i → backward A i = 0) (hb : ∀ i, n < i → backward B i = 0) (x : V) :
    f (endAt A m x) = endAt B n (f x) := by
  rw [endAt_apply, endAt_apply,
    valueAtOne_extend _ m (m+n) (by omega) (fun i hi => by simp [runAt,ha i hi]),
    valueAtOne_extend _ n (m+n) (by omega) (fun i hi => by simp [runAt,hb i hi])]
  unfold valueAtOne
  rw [map_sum]
  exact Finset.sum_congr rfl (fun i _ => backward_natural f A B h i x)

#print axioms endAt_natural
end HigherReconstruction.ContactFormal
