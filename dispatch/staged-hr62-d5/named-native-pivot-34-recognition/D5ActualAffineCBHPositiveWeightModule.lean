import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Module.Defs

/-! The positive-weight Nakayama step needs neither finite generation
of the module nor a chosen finite-length grading. The supplied
coefficient maps must separate elements and shift by the true degrees. -/
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Extending.AffinePresentation
open scoped BigOperators

universe u v w
variable {R : Type u} [CommSemiring R]
variable {M : Type v} [AddCommMonoid M] [Module R M]
variable {ι : Type w} [Fintype ι]

theorem positiveWeightSpanningModule_zero (x : ι → R) (degree : ι → ℕ)
    (hdegree : ∀ i, 0 < degree i) (coeff : ℕ → M →+ M)
    (hseparate : ∀ m : M, (∀ n, coeff n m = 0) → m = 0)
    (hshift : ∀ n i m, coeff n (x i • m) =
      if degree i ≤ n then x i • coeff (n - degree i) m else 0)
    (hspan : ∀ m : M, ∃ a : ι → M, m = ∑ i, x i • a i) :
    ∀ m : M, m = 0 := by
  have hall : ∀ (n : ℕ) (m : M), coeff n m = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro m
      obtain ⟨a, rfl⟩ := hspan m
      rw [map_sum]
      apply Finset.sum_eq_zero
      intro i _
      rw [hshift]
      by_cases hi : degree i ≤ n
      · have hp := hdegree i
        have hl : n - degree i < n := by omega
        rw [if_pos hi, ih _ hl (a i), smul_zero]
      · rw [if_neg hi]
  exact fun m => hseparate m (fun n => hall n m)

#print axioms positiveWeightSpanningModule_zero
end AffinePresentation
