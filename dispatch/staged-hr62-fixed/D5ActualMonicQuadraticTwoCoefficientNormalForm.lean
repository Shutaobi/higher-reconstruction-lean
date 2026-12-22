import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.BigOperators.Fin

/-! Explicit two-coefficient normal form for a quotient by a
monic degree-two equation. Proven by division by the supplied
monic polynomial; no Choice-dependent rank computation. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open Polynomial
universe u
variable {R : Type u} [CommRing R] [Nontrivial R]

def twoMonomialRepresentative (a : R × R) : Polynomial R :=
  monomial 0 a.1 + monomial 1 a.2

def twoMonomialCoefficients (p : Polynomial R) : R × R :=
  (p.coeff 0, p.coeff 1)

theorem twoMonomial_coeff_read (a : R × R) :
    twoMonomialCoefficients (twoMonomialRepresentative a) = a := by
  cases a with
  | mk a b =>
    simp [twoMonomialCoefficients, twoMonomialRepresentative]

private theorem twoMonomial_degree_bound (a : R × R) :
    (twoMonomialRepresentative a).degree ≤ (1 : WithBot ℕ) := by
  unfold twoMonomialRepresentative
  exact (degree_add_le _ _).trans
    (max_le ((degree_monomial_le 0 _).trans (by decide : ((0 : ℕ) : WithBot ℕ) ≤ 1))
      (degree_monomial_le 1 _))

theorem twoMonomial_mod_fixed {f : Polynomial R} (hm : f.Monic)
    (hd : f.degree = (2 : WithBot ℕ)) (a : R × R) :
    (twoMonomialRepresentative a) %ₘ f = twoMonomialRepresentative a := by
  apply (modByMonic_eq_self_iff hm).mpr
  rw [hd]
  exact (twoMonomial_degree_bound a).trans_lt (by decide : (1 : WithBot ℕ) < 2)

theorem twoMonomial_actual_remainder {f : Polynomial R} (hm : f.Monic)
    (hd : f.degree = (2 : WithBot ℕ)) (p : Polynomial R) :
    twoMonomialRepresentative (twoMonomialCoefficients (p %ₘ f)) = p %ₘ f := by
  have hh : f.degree ≤ ((2 : ℕ) : WithBot ℕ) := (show f.degree = ((2 : ℕ) : WithBot ℕ) from hd).le
  have h := sum_modByMonic_coeff (p := p) hm (n := 2) hh
  rw [Fin.sum_univ_two] at h
  exact h

#print axioms twoMonomial_coeff_read
#print axioms twoMonomial_mod_fixed
#print axioms twoMonomial_actual_remainder
end HigherReconstruction.D5ActualAffine
end
