import HigherReconstruction.HHBarSmithPotential
import Mathlib.Data.Fintype.Perm
noncomputable section
namespace HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarDesuspension
  HigherReconstruction.HHBarMap HigherReconstruction.BarMarked
set_option linter.unusedSectionVars false
set_option maxHeartbeats 650000
variable {k A B C : Type*} [Field k]
    {d : Bool} {g : A → ℤ} {h : B → ℤ} {p q i n : ℤ}

/-! Normalized symmetric first-graph evaluation over a finite alphabet.
Each θ-derivative on a degree-one generator is the Kronecker pairing.
Permutations with equal labels are retained, including their multiplicity;
the normalization is n!, not the number of different monomials. -/
namespace Smith
variable {I : Type*} [Fintype I] [DecidableEq I] {j : ℕ} [CharZero k]

def partials (k : Type*) [Field k] (d a : Fin j → I) : k :=
  ∏ i, if a i = d i then 1 else 0

theorem kronecker (d a : Fin j → I) :
    partials k d a = if a = d then 1 else 0 := by
  split
  · next e => simp [partials,e]
  · next e =>
    obtain ⟨i,h⟩ := Function.ne_iff.mp e
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [if_neg h])

def symmetric (k : Type*) [Field k] (d a : Fin j → I) : k :=
  (∑ σ : Equiv.Perm (Fin j), partials k (d ∘ σ) a) / (Nat.factorial j : k)

theorem ind_perm (d : Fin j → I) (σ : Equiv.Perm (Fin j)) :
    ind (d ∘ σ) = ind d :=
  Equiv.sum_comp σ (fun i => Finsupp.single (d i) (1:ℕ))

theorem sym_total (d : Fin j → I) : (∑ a, symmetric k d a) = 1 := by
  simp only [symmetric,kronecker,div_eq_mul_inv,← Finset.sum_mul]
  rw [Finset.sum_comm]
  have hn : (Nat.factorial j : k) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_pos j).ne'
  simp [Fintype.card_perm,mul_inv_cancel₀ hn]

theorem sym_zero {d a : Fin j → I} (h : ind d ≠ ind a) : symmetric k d a = 0 := by
  have e : ∀ σ : Equiv.Perm (Fin j), a ≠ d ∘ σ := by
    intro σ c
    exact h ((ind_perm d σ).symm.trans (congrArg ind c.symm))
  simp [symmetric,kronecker,e]

/-- A monomial h_d contributes its own coefficient after summing the
normalized partial derivatives on every ordered degree-one input. -/
theorem sym_sum (d : Fin j → I) (v : k) :
    (∑ a, if ind d = ind a then v * symmetric k d a else 0) = v := by
  rw [show (∑ a, if ind d = ind a then v * symmetric k d a else 0) =
      ∑ a, v * symmetric k d a from by
    apply Finset.sum_congr rfl
    intro a _
    split
    · rfl
    · next h => rw [sym_zero h,mul_zero]]
  rw [← Finset.mul_sum,sym_total,mul_one]

end Smith

#print axioms Smith.sym_total
#print axioms Smith.sym_sum
end HigherReconstruction.Characteristic.Unfold
