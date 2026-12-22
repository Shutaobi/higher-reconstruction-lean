import HigherReconstruction.ContactFormalEvaluate

/-! The formal right integrator is itself polynomial on an order-raising
nilpotent cut. We prove the bound on the actual backward endomorphism
sequence; pointwise continuity or analytic exponentials are unnecessary. -/

noncomputable section
namespace HigherReconstruction.ContactFormal
open Finset Finset.Nat
open HigherReconstruction.Moser.FormalFlow

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

theorem backward_succ_apply (A : ℕ → Module.End k V) (n : ℕ) (x : V) :
    backward A (n+1) x =
      ((n+1 : ℕ) : k)⁻¹ •
      ∑ j : Fin (n+1), -(backward A j.val (A (n-j.val) x)) := by
  unfold backward
  rw [solution_succ]
  unfold convolution rightOperator
  simp only [LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.neg_apply,
    LinearMap.flip_apply]
  rfl

theorem backward_preserves (F : ℕ → Submodule k V) (A : ℕ → Module.End k V)
    (hA : ∀ i r x, x ∈ F r → A i x ∈ F r) :
    ∀ n r x, x ∈ F r → backward A n x ∈ F r := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => intro r x hx; simpa [backward] using hx
    | succ n =>
      intro r x hx
      rw [backward_succ_apply]
      apply (F r).smul_mem
      apply (F r).sum_mem
      intro j _
      exact (F r).neg_mem (ih j.val j.isLt r _ (hA _ _ _ hx))

theorem backward_coeff_bound (F : ℕ → Submodule k V)
    (step : ∀ p, F (p+1) ≤ F p)
    (A : ℕ → Module.End k V) (d : ℕ)
    (hAd : ∀ i, d < i → A i = 0)
    (hAF : ∀ i r v, v ∈ F r → A i v ∈ F (r+1)) :
    ∀ r l n x, r * (d+1) < n → x ∈ F l → backward A n x ∈ F (l+r+1) := by
  intro r
  induction r with
  | zero =>
    intro l n x hn hx
    cases n with
    | zero => omega
    | succ n =>
      rw [backward_succ_apply]
      apply (F (l+1)).smul_mem
      apply (F (l+1)).sum_mem
      intro j _
      exact (F (l+1)).neg_mem
        (backward_preserves F A (fun i p v h => step p (hAF i p v h)) j.val (l+1) _ (hAF _ l _ hx))
  | succ r ih =>
    intro l n x hn hx
    cases n with
    | zero => omega
    | succ n =>
      rw [backward_succ_apply]
      apply (F (l+(r+1)+1)).smul_mem
      apply (F (l+(r+1)+1)).sum_mem
      intro j _
      by_cases hd : d < n-j.val
      · rw [hAd _ hd, LinearMap.zero_apply, map_zero, neg_zero]
        exact (F _).zero_mem
      · have hj : r * (d+1) < j.val := by
          rw [Nat.succ_mul] at hn
          omega
        rw [← show l+1+r+1 = l+(r+1)+1 by omega]
        exact (F _).neg_mem (ih (l+1) j.val _ hj (hAF _ l _ hx))

theorem backward_has_bound (F : ℕ → Submodule k V)
    (F0 : F 0 = ⊤) (step : ∀ p, F (p+1) ≤ F p)
    (A : ℕ → Module.End k V) (d : ℕ)
    (hAd : ∀ i, d < i → A i = 0)
    (hAF : ∀ i r v, v ∈ F r → A i v ∈ F (r+1))
    (r : ℕ) (hF : F (r+1) = ⊥) :
    ∀ n, r * (d+1) < n → backward A n = 0 := by
  intro n hn
  ext x
  have h : x ∈ F 0 := by rw [F0]; simp
  have q := backward_coeff_bound F step A d hAd hAF r 0 n x hn h
  rw [zero_add] at q
  rw [hF, Submodule.mem_bot] at q
  exact q

#print axioms backward_has_bound
end HigherReconstruction.ContactFormal
