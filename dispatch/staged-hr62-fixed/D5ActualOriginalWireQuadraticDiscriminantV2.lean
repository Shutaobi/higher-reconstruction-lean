import D5ActualOriginalWireQuadraticConstantLeading
import HROriginalKMFiveRootPolynomial

/-! In the literal original monic Wire equation, take the
discriminant of the constant term as a polynomial in the original
Yhat. Its five factors use exactly the original Zhat and roots. -/
open scoped BigOperators
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalWireBase

open Polynomial
open HigherReconstruction.D5Contact.Formal.Geometry.Weyl
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMFiveRootPolynomial

universe u
variable (K : Type u) [Field K]

theorem originalTargetQuadraticConst_Y_discriminant :
    ((originalTargetQuadraticConst K).coeff 1) ^ 2 -
        4 * (originalTargetQuadraticConst K).coeff 2 *
          (originalTargetQuadraticConst K).coeff 0 =
      4 * (∏ j : Fin 5, (z K + root K j ^ 2)) := by
  have hsigma (n : ℕ) : sigmaFive (root K) n = sigma K n := rfl
  have hp : (-(z K)) ^ 2 + sigmaFive (root K) 2 * (-(z K)) + sigmaFive (root K) 4 =
      p K := by
    simp only [hsigma, p]
    ring
  have hs : sigmaFive (root K) 1 * (-(z K)) ^ 2 + sigmaFive (root K) 3 * (-(z K)) +
        sigmaFive (root K) 5 = z K * s K + sigma K 5 := by
    simp only [hsigma, s]
    ring
  have hf := exactFiveRoot_evenOdd (root K) (-(z K))
  rw [hp, hs] at hf
  have hprod : (familyF (root K)).eval (-(z K)) = -(∏ j : Fin 5, (z K + root K j ^ 2)) := by
    rw [familyF, Polynomial.eval_prod]
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, Fin.prod_univ_five]
    ring
  calc
    ((originalTargetQuadraticConst K).coeff 1) ^ 2 -
          4 * (originalTargetQuadraticConst K).coeff 2 *
            (originalTargetQuadraticConst K).coeff 0 =
        (2 * sigma K 5) ^ 2 - 4 * z K *
          (-(p K) ^ 2 - z K * (s K) ^ 2 - (2 * sigma K 5) * s K) := by
      rw [originalTargetQuadraticConst_Y_expansion K]
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow,
        Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
      norm_num
    _ = -4 * (familyF (root K)).eval (-(z K)) := by
      rw [hf]
      ring
    _ = 4 * (∏ j : Fin 5, (z K + root K j ^ 2)) := by
      rw [hprod]
      ring

#print axioms originalTargetQuadraticConst_Y_discriminant

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalWireBase
end
