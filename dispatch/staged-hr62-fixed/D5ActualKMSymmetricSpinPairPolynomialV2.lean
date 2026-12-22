import D5GeoKMUniversalFirstActualVPolynomial
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! Elementary symmetric coefficients in the genuine original five
Cartan factors, with the last pair specialized to a and -a. This leaf
does not identify any geometric curve or chosen tilting bundle. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
universe u v
variable {R : Type v} [CommRing R]
open Polynomial

def actualKMFiveCoefficientPolynomial (s : ℕ → R) : Polynomial R :=
  C (s 0) * X ^ 5 + C (s 1) * X ^ 4 + C (s 2) * X ^ 3 +
    C (s 3) * X ^ 2 + C (s 4) * X + C (s 5)

theorem actualKMFiveCoefficientPolynomial_coeff (s : ℕ → R) (j : Fin 6) :
    (actualKMFiveCoefficientPolynomial s).coeff (5 - j.val) = s j.val := by
  fin_cases j <;> simp [actualKMFiveCoefficientPolynomial, Polynomial.coeff_add,
    Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]

theorem actualKMFiveOppositePair_coefficients
    (s : ℕ → R) (a b c d : R)
    (h : actualKMFiveCoefficientPolynomial s = (X + C a) * (X + C b) * (X + C c) * (X + C d) * (X + C (-d))) :
    s 1 = a + b + c ∧ s 2 = a*b + a*c + b*c - d^2 ∧
      s 3 = a*b*c - d^2*(a+b+c) ∧ s 4 = -(d^2*(a*b+a*c+b*c)) ∧
      s 5 = -(d^2*(a*b*c)) := by
  let t : ℕ → R
    | 0 => 1
    | 1 => a+b+c
    | 2 => a*b+a*c+b*c-d^2
    | 3 => a*b*c-d^2*(a+b+c)
    | 4 => -(d^2*(a*b+a*c+b*c))
    | 5 => -(d^2*(a*b*c))
    | _ => 0
  have he : (X + C a) * (X + C b) * (X + C c) * (X + C d) * (X + C (-d)) =
      actualKMFiveCoefficientPolynomial t := by
    dsimp only [actualKMFiveCoefficientPolynomial, t]
    simp only [map_one, map_add, map_sub, map_mul, map_pow, map_neg]
    ring
  have hh (j : Fin 6) : s j.val = t j.val :=
    (actualKMFiveCoefficientPolynomial_coeff s j).symm.trans
      ((congrArg (fun z : Polynomial R => z.coeff (5-j.val)) (h.trans he)).trans
        (actualKMFiveCoefficientPolynomial_coeff t j))
  exact ⟨hh 1, hh 2, hh 3, hh 4, hh 5⟩

variable (K : Type u) [Field K]

theorem originalKMSigma_read_literal_constants
    (f : OldUBase K →+* Polynomial R) (a : Fin 5 → R)
    (ha : ∀ j, f (oldURoot K j) = Polynomial.C (a j)) (n : ℕ) :
    f (oldUSigma K n) =
      Polynomial.C (∑ J ∈ (Finset.univ : Finset (Fin 5)).powersetCard n, ∏ j ∈ J, a j) := by
  simp only [oldUSigma, map_sum, map_prod, ha]

#print axioms actualKMFiveCoefficientPolynomial_coeff
#print axioms actualKMFiveOppositePair_coefficients
#print axioms originalKMSigma_read_literal_constants
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
