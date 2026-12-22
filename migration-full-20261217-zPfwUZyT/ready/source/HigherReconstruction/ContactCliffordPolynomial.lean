import HigherReconstruction.ContactCliffordSigns
import Mathlib.Algebra.MvPolynomial.Funext

/-! After stripping the common Koszul sign, all Laurent extension
identities of a fixed finite collection of word inputs are polynomial
identities. The genuine infinite grid of even q-exponents detects
them; the proof does not incorrectly use density of even powers in a
formal-local topology. -/

noncomputable section
namespace HigherReconstruction.ContactFormal.Clifford

open MvPolynomial Set
variable {k σ : Type*} [Field k] [CharZero k]

lemma integer_grid_infinite : (Set.range (fun q : ℤ => (q : k))).Infinite :=
  Set.infinite_range_of_injective (Int.cast_injective (α:=k))

theorem polynomial_by_even_exponents (P Q : MvPolynomial σ k)
    (h : ∀ b : σ → ℤ, eval (fun j => ((2*b j : ℤ) : k) / 2) P =
      eval (fun j => ((2*b j : ℤ) : k) / 2) Q) : P = Q := by
  apply MvPolynomial.funext_set (fun _ => Set.range fun z : ℤ => (z : k))
    (fun _ => integer_grid_infinite)
  intro x hx
  choose b hb using fun j => hx j (Set.mem_univ j)
  have d (j : σ) : (((2*b j : ℤ) : k) / 2) = x j := by
    simp only [Int.cast_mul,Int.cast_ofNat, ← hb j]
    field_simp
  simpa only [d] using h b

theorem polynomial_at_all_exponents (P Q : MvPolynomial σ k)
    (h : ∀ b : σ → ℤ, eval (fun j => ((2*b j : ℤ) : k) / 2) P =
      eval (fun j => ((2*b j : ℤ) : k) / 2) Q) (b : σ → ℤ) :
    eval (fun j => (b j : k) / 2) P = eval (fun j => (b j : k) / 2) Q := by
  rw [polynomial_by_even_exponents P Q h]

#print axioms polynomial_by_even_exponents
#print axioms polynomial_at_all_exponents
end HigherReconstruction.ContactFormal.Clifford
