import D5GeoActualCartanCentralJacobianIdeal
import Mathlib.Tactic.FinCases

/-! Five coefficient functionals in the original ambient polynomial
ring. The Y³ coefficient includes the contribution from Z², exactly
as required by Z² = −4Y³. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Weyl.CentralTjurina
universe u
variable (K : Type u) [Field K]

abbrev yDegree (n : ℕ) : Fin 3 →₀ ℕ := Finsupp.single (1 : Fin 3) n
abbrev zDegree (n : ℕ) : Fin 3 →₀ ℕ := Finsupp.single (2 : Fin 3) n

def coefficients : Raw K →ₗ[K] (Fin 5 → K) where
  toFun p := ![MvPolynomial.coeff 0 p, MvPolynomial.coeff (yDegree 1) p,
    MvPolynomial.coeff (yDegree 2) p,
    MvPolynomial.coeff (yDegree 3) p - 4 * MvPolynomial.coeff (zDegree 2) p,
    MvPolynomial.coeff (zDegree 1) p]
  map_add' p q := by
    funext j
    fin_cases j <;> simp
    all_goals ring
  map_smul' a p := by
    funext j
    fin_cases j <;> simp [smul_eq_mul]
    all_goals ring

def linearNormal (v : Fin 5 → K) : Raw K :=
  MvPolynomial.C (v 0) + MvPolynomial.C (v 1) * Y K +
    MvPolynomial.C (v 2) * Y K^2 + MvPolynomial.C (v 3) * Y K^3 +
    MvPolynomial.C (v 4) * Z K

set_option linter.unusedSimpArgs false in
theorem coefficients_linearNormal (v : Fin 5 → K) : coefficients K (linearNormal K v) = v := by
  funext j
  fin_cases j <;>
    simp [coefficients, linearNormal, MvPolynomial.coeff_X', MvPolynomial.coeff_X_pow,
      Finsupp.single_eq_single_iff, yDegree, zDegree, eq_comm]
  all_goals ring

#print axioms coefficients_linearNormal
end HigherReconstruction.D5Contact.Formal.Geometry.Weyl.CentralTjurina
