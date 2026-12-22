import HigherReconstruction.GYMinimal
import HigherReconstruction.MoserSeries

/-!
# Weighted coefficient tails on the same minimal quotient

The weight cutoff reads the very same completed word coefficients as
`Van`. Only their indexing changes. In particular both containments are
inside the original quotient `A`, along its supplied `q.ρ`.
-/

noncomputable section
namespace HigherReconstruction.PCDual.GZ.Jacobi.Weights

open HigherReconstruction.Moser
open scoped Classical

universe u
variable {k J A : Type u} [Field k] [Ring A] [Algebra k A]

/-- The image of the literal weight-coefficient tail under the original
quotient map. No closure or homogeneous kernel hypothesis is used. -/
def weightedQuotientTail (q : MinPres k J A) (w : J → ℕ) (n : ℕ) : Set A :=
  {a | ∃ x : Free k J, (∀ v : List J, wt w v < n → c k v x = 0) ∧ q.ρ x = a}

/-- A witness for the original radical power already vanishes on all words
below the corresponding positive weight cutoff. -/
theorem radicalPower_subset_weightedQuotientTail [Fintype J]
    (q : MinPres k J A) (w : J → ℕ) (hw : ∀ j, 0 < w j) (n : ℕ) :
    (((Ring.jacobson A) ^ n : Ideal A) : Set A) ⊆ weightedQuotientTail q w n := by
  intro a ha
  obtain ⟨x, hx, he⟩ := (q.powers n a).mp ha
  change ∃ y : Free k J, (∀ v : List J, wt w v < n → c k v y = 0) ∧ q.ρ y = a
  exact ⟨x, fun v hv => hx v (lt_of_le_of_lt (wt_lower hw v) hv), he⟩

/-- A large enough weight cutoff gives a witness for the actual radical
power. The (+1) keeps the bound valid even for the empty alphabet. -/
theorem weightedQuotientTail_subset_radicalPower [Fintype J]
    (q : MinPres k J A) (w : J → ℕ) (n : ℕ) :
    weightedQuotientTail q w (Finset.univ.sup w * n + 1) ⊆
      (((Ring.jacobson A) ^ n : Ideal A) : Set A) := by
  intro a ha
  change (∃ x : Free k J, (∀ v : List J, wt w v < Finset.univ.sup w * n + 1 →
    c k v x = 0) ∧ q.ρ x = a) at ha
  obtain ⟨x, hx, he⟩ := ha
  have hv : Van n x := by
    intro v hlen
    have hb := (wt_upper (w := w) v).trans (Nat.mul_le_mul_left _ hlen.le)
    exact hx v (Nat.lt_succ_of_le hb)
  exact (q.powers n a).mpr ⟨x, hv, he⟩

#print axioms Weights.radicalPower_subset_weightedQuotientTail
#print axioms Weights.weightedQuotientTail_subset_radicalPower
end HigherReconstruction.PCDual.GZ.Jacobi.Weights
end
