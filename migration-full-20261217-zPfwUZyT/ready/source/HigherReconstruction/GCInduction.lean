import HigherReconstruction.GSLiftJac

/-!
# Induction on completed series via finite-order approximation
-/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Jacobi
open HigherReconstruction.CompletedFiltration
open HigherReconstruction.Moser
open HigherReconstruction.CompletedPathProduct (sumCuts sumCuts_congr sumCuts_zero
  sumCuts_only_first wordDegree sumCuts_add sumCuts_mul_left sumCuts_mul_right)
open scoped TensorProduct Classical
universe u
variable {k J : Type u} [Field k]

namespace Chain
open Substitution
variable {K : Type u} [Fintype J] [Fintype K]

/-- A convergence induction rule for the full, non-polynomial series algebra. -/
theorem series_induction (P : Free k J → Prop)
    (h₁ : P 1)
    (hadd : ∀ x y, P x → P y → P (x+y))
    (hsc : ∀ r : k, ∀ x, P x → P (r • x))
    (hcons : ∀ a : J, ∀ x, P x → P (letter k a * x))
    (hlim : ∀ x, (∀ n, ∃ y, P y ∧ Van n (x-y)) → P x)
    (x : Free k J) : P x := by
  have h₀ : P 0 := by simpa only [zero_smul] using hsc 0 1 h₁
  have hsum (z : J → Free k J) (h : ∀ a, P (z a)) (s : Finset J) : P (∑ a ∈ s, z a) := by
    induction s using Finset.induction_on with
    | empty => rwa [Finset.sum_empty]
    | insert a s ha ih => rw [Finset.sum_insert ha];exact hadd _ _ (h a) ih
  apply hlim
  intro n
  induction n generalizing x with
  | zero => exact ⟨0,h₀,Van.zero _⟩
  | succ n ih =>
    choose z hz he using fun a : J => ih (tail a x)
    refine ⟨augFree k J x • (1 : Free k J) + ∑ a, letter k a * z a,
      hadd _ _ (hsc _ _ h₁) (hsum _ (fun a => hcons _ _ (hz a)) _),?_⟩
    conv => arg 2;lhs;rw [expand x]
    rw [add_sub_add_left_eq_sub,←Finset.sum_sub_distrib]
    simp only [←mul_sub]
    exact van_step (letter_order k) he

/- Equality extends from approximants if two operations lose at most one arrow. -/
omit [Fintype J] [Fintype K] in
theorem extend_eq {f g : Free k J → Free k K}
    (hf : ∀ x y n, Van (n+1) (x-y) → Van n (f x - f y))
    (hg : ∀ x y n, Van (n+1) (x-y) → Van n (g x - g y))
    (x : Free k J) (h : ∀ n, ∃ y, f y = g y ∧ Van n (x-y)) : f x = g x := by
  apply sub_eq_zero.mp
  apply Van.zero_of_all
  intro n
  obtain ⟨y,he,hy⟩ := h (n+1)
  have hu := (hf x y n hy).sub (hg x y n hy)
  rwa [he,sub_sub_sub_cancel_right] at hu

#print axioms series_induction
#print axioms extend_eq
end Chain
end HigherReconstruction.PCDual.GZ.Jacobi
