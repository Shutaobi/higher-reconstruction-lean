import HigherReconstruction.ContactFormalTwist

/-! For ODE coefficients polynomial in time, order-raising forces a
polynomial, not merely a formal solution, on every finite nilpotent cut.
The explicit degree bound makes endpoint evaluation legitimate. -/

noncomputable section
namespace HigherReconstruction.ContactFormal
open Finset Finset.Nat
open HigherReconstruction.Moser.FormalFlow

variable {k V : Type*} [Field k] [CharZero k] [AddCommGroup V] [Module k V]

omit [CharZero k] in
theorem coefficients_in_filtration (F : ℕ → Submodule k V)
    (F0 : F 0 = ⊤)
    (A : ℕ → Module.End k V) (d : ℕ)
    (hAd : ∀ i, d < i → A i = 0)
    (hAF : ∀ i r v, v ∈ F r → A i v ∈ F (r+1))
    (v₀ : V) :
    ∀ r n, r * (d+1) < n → solution A v₀ n ∈ F (r+1) := by
  intro r
  induction r with
  | zero =>
    intro n hn
    cases n with
    | zero => omega
    | succ n =>
      rw [solution_succ]
      apply (F 1).smul_mem
      apply (F 1).sum_mem
      intro j _
      exact hAF _ 0 _ (by rw [F0]; simp)
  | succ r ih =>
    intro n hn
    cases n with
    | zero => omega
    | succ n =>
      rw [solution_succ]
      apply (F (r+1+1)).smul_mem
      apply (F (r+1+1)).sum_mem
      intro j _
      by_cases hd : d < n-j.val
      · rw [hAd _ hd, LinearMap.zero_apply]
        exact (F (r+1+1)).zero_mem
      · have hj : r * (d+1) < j.val := by
          rw [Nat.succ_mul] at hn
          omega
        exact hAF _ (r+1) _ (ih _ hj)

omit [CharZero k] in
theorem solution_has_bound (F : ℕ → Submodule k V)
    (F0 : F 0 = ⊤) (A : ℕ → Module.End k V) (d : ℕ)
    (hAd : ∀ i, d < i → A i = 0)
    (hAF : ∀ i r v, v ∈ F r → A i v ∈ F (r+1))
    (v₀ : V) (r : ℕ) (hF : F (r+1) = ⊥) :
    ∀ n, r * (d+1) < n → solution A v₀ n = 0 := by
  intro n hn
  have h := coefficients_in_filtration F F0 A d hAd hAF v₀ r n hn
  rw [hF, Submodule.mem_bot] at h
  exact h

#print axioms solution_has_bound
end HigherReconstruction.ContactFormal
