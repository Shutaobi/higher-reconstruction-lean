import HigherReconstruction.D5GeoMOVCoefficients
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Coeff

/-! Turn the exact integral, denominator-cleared statement of (2.3.b)
into the legacy pointwise Hilbert input on the same graded blocks. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.MOV
open scoped BigOperators Polynomial
open Polynomial
universe u

def adjacentOver {R : Type*} [Add R] (x : V → R) : V → R :=
  ![x 1,x 0+x 2,x 1+x 3+x 4,x 2,x 2]

def polynomialNumerator (i j : V) : ℤ[X] :=
  (if i=j then 1 else 0) + (if i=reflect j then X^8 else 0)

def PolynomialCleared (p : V → V → ℤ[X]) : Prop :=
  ∀ i j, p i j * (1+X^2) - adjacentOver (p i) j * X = polynomialNumerator i j

theorem coeff_adjacent (p : V → ℤ[X]) (j : V) (n : ℕ) :
    (adjacentOver p j).coeff n = adjacent (fun r => (p r).coeff n) j := by
  fin_cases j <;> simp [adjacentOver,adjacent]

theorem coeff_numerator (i j : V) (n : ℕ) :
    (polynomialNumerator i j).coeff n = numerator n i j := by
  rw [polynomialNumerator,numerator,coeff_add]
  have h₁ : (if i=j then (1 : ℤ[X]) else 0).coeff n =
      (if n=0 ∧ i=j then 1 else 0) := by
    split <;> simp_all [Polynomial.coeff_one]
  have h₂ : (if i=reflect j then (X^8 : ℤ[X]) else 0).coeff n =
      (if n=8 ∧ i=reflect j then 1 else 0) := by
    split <;> simp_all [coeff_X_pow,eq_comm]
  rw [h₁,h₂]

theorem eval_numerator (i j : V) (z : ℤ) :
    (polynomialNumerator i j).eval z =
      (if i=j then 1 else 0)+(if i=reflect j then z^8 else 0) := by
  rw [polynomialNumerator,eval_add]
  have h₁ : (if i=j then (1 : ℤ[X]) else 0).eval z = (if i=j then 1 else 0) := by
    split <;> simp_all
  have h₂ : (if i=reflect j then (X^8 : ℤ[X]) else 0).eval z =
      (if i=reflect j then z^8 else 0) := by
    split <;> simp_all
  rw [h₁,h₂]

theorem coefficients_of_polynomial {p : V → V → ℤ[X]} (h : PolynomialCleared p) :
    Cleared (fun n i j => (p i j).coeff n) := by
  intro n i j
  have g := congrArg (fun f : ℤ[X] => f.coeff n) (h i j)
  dsimp only at g
  have t := coeff_mul_X_pow' (adjacentOver (p i) j) 1 n
  rw [pow_one] at t
  rw [mul_add,mul_one,coeff_sub,coeff_add,coeff_mul_X_pow',t,coeff_numerator] at g
  rw [show (if 1 ≤ n then (adjacentOver (p i) j).coeff (n-1) else 0) =
      adjacent (fun r => shift (fun n i j => (p i j).coeff n) 1 n i r) j by
    by_cases h₁ : 1≤n
    · simp [h₁,shift,coeff_adjacent]
    · fin_cases j <;> simp [h₁,shift,adjacent]] at g
  exact g

theorem polynomial_model_coeff {p : V → V → ℤ[X]} (h : PolynomialCleared p)
    (n : ℕ) (i j : V) : (p i j).coeff n = canonical n i j :=
  congrFun (congrFun (congrFun (coefficient_unique (coefficients_of_polynomial h)) n) i) j

def canonicalPoly (i j : V) : ℤ[X] :=
  ∑ q : Fin 7, Polynomial.monomial q.val (coefficientTable q i j)

theorem canonicalPoly_coeff (i j : V) (n : ℕ) :
    (canonicalPoly i j).coeff n = canonical n i j := by
  rw [canonicalPoly,finset_sum_coeff]
  by_cases h : n<7
  · let q : Fin 7 := ⟨n,h⟩
    rw [Finset.sum_eq_single q]
    · simp [q,canonical,h]
    · intro r hr ne
      have hn : r.val ≠ n := fun e => ne (Fin.ext e)
      simp [coeff_monomial,hn]
    · simp
  · rw [canonical,dif_neg h]
    apply Finset.sum_eq_zero
    intro q hq
    have e : q.val ≠ n := by intro eq; exact h (eq ▸ q.isLt)
    simp [coeff_monomial,e]

theorem canonicalPoly_clear : PolynomialCleared canonicalPoly := by
  intro i j
  apply Polynomial.ext
  intro n
  have t := coeff_mul_X_pow' (adjacentOver (canonicalPoly i) j) 1 n
  rw [pow_one] at t
  rw [mul_add,mul_one,coeff_sub,coeff_add,coeff_mul_X_pow',t,coeff_numerator,canonicalPoly_coeff]
  have h₁ : (if 1 ≤ n then (adjacentOver (canonicalPoly i) j).coeff (n-1) else 0) =
      adjacent (fun r => shift canonical 1 n i r) j := by
    by_cases g : 1≤n
    · simp [g,shift,coeff_adjacent,canonicalPoly_coeff]
    · fin_cases j <;> simp [g,shift,adjacent]
  rw [h₁]
  have h₂ : (if 2 ≤ n then (canonicalPoly i j).coeff (n-2) else 0) = shift canonical 2 n i j := by
    simp [shift,canonicalPoly_coeff]
  rw [h₂]
  exact canonical_cleared n i j

#print axioms canonicalPoly_clear
theorem polynomial_unique {p : V → V → ℤ[X]} (h : PolynomialCleared p) :
    p = canonicalPoly := by
  funext i j
  apply Polynomial.ext
  intro n
  rw [polynomial_model_coeff h,canonicalPoly_coeff]

#print axioms polynomial_unique

variable {K P : Type u} [Field K] [Ring P] [Algebra K P] {D : Diagram (0 : Weyl.Vec K) P}
variable {n : ℕ} (pieces : V → V → Fin n → Submodule K P)

def seriesPoly (i j : V) : ℤ[X] :=
  ∑ q : Fin n, Polynomial.monomial q.val (Module.finrank K (pieces i j q) : ℤ)

theorem eval_seriesPoly (i j : V) (z : ℤ) : (seriesPoly pieces i j).eval z = series pieces i j z := by
  rw [seriesPoly,eval_finset_sum]
  simp [series]

def Hilbert.ofPolynomial
    (g : ∀ i j, (∀ q, pieces i j q) ≃ₗ[K] block D i j)
    (sum : ∀ i j x, ((g i j) x).val = ∑ q, (x q).val)
    (eq : PolynomialCleared (seriesPoly pieces)) : Hilbert D where
  n := n
  pieces := pieces
  grading := g
  graded_sum := sum
  mov z i j := by
    have h := congrArg (fun p : ℤ[X] => p.eval z) (eq i j)
    have adj : (adjacentOver (seriesPoly pieces i) j).eval z =
      adjacent (fun r => series pieces i r z) j := by
      fin_cases j <;> simp [adjacentOver,adjacent,eval_seriesPoly]
    simp only [eval_sub,eval_mul,eval_add,eval_one,eval_pow,eval_X,eval_seriesPoly,adj] at h
    rw [eval_numerator] at h
    simpa only [mul_comm z] using h

theorem coeff_seriesPoly_at (i j : V) (q : Fin n) :
    (seriesPoly pieces i j).coeff q.val = (Module.finrank K (pieces i j q) : ℤ) := by
  rw [seriesPoly,finset_sum_coeff,Finset.sum_eq_single q]
  · simp
  · intro r hr e
    have h : q.val ≠ r.val := fun v => e (Fin.ext v.symm)
    simp [coeff_monomial,Ne.symm h]
  · simp

theorem graded_rank (h : PolynomialCleared (seriesPoly pieces)) (i j : V) (q : Fin n) :
    (Module.finrank K (pieces i j q) : ℤ) = canonical q.val i j :=
  (coeff_seriesPoly_at pieces i j q).symm.trans (polynomial_model_coeff h q.val i j)

#print axioms graded_rank
#print axioms coefficients_of_polynomial
#print axioms polynomial_model_coeff
#print axioms Hilbert.ofPolynomial
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.MOV
