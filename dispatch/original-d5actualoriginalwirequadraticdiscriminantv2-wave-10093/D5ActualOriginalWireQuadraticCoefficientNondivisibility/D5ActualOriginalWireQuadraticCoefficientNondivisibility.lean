import D5ActualOriginalWireQuadraticConstantLeading
import HROriginalKMFiveRootPolynomial

/-! The original Yhat-linear coefficient does not vanish modulo the
literal Zhat. The read keeps all five original Cartan variables. -/
open scoped BigOperators
noncomputable section

namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalWireBase

open HROriginalKMOriginalCartanBase
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMFiveRootPolynomial

universe u
variable (K : Type u) [Field K] [CharZero K]

theorem originalWireZ_not_dvd_quadratic_Y_linear :
    ¬ z K ∣ (originalTargetQuadraticConst K).coeff 1 := by
  have hc : (originalTargetQuadraticConst K).coeff 1 = 2 * sigma K 5 := by
    rw [originalTargetQuadraticConst_Y_expansion K]
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
    norm_num
  rw [hc]
  let f : Coeff K →+* OriginalParameters K :=
    MvPolynomial.eval₂Hom MvPolynomial.C (fun
      | none => 0
      | some j => MvPolynomial.X j)
  have hz : f (z K) = 0 := MvPolynomial.eval₂Hom_X' _ _ _
  have hroot (j : Fin 5) : f (root K j) = MvPolynomial.X j := MvPolynomial.eval₂Hom_X' _ _ _
  have hsig : f (sigma K 5) = ∏ j : Fin 5, (MvPolynomial.X j : OriginalParameters K) := by
    have hbase : sigma K 5 = ∏ j : Fin 5, root K j := sigmaFive_product (root K)
    rw [hbase, map_prod]
    simp only [hroot]
  have hp : (∏ j : Fin 5, (MvPolynomial.X j : OriginalParameters K)) ≠ 0 := by
    simp only [Fin.prod_univ_five, ne_eq, mul_eq_zero, MvPolynomial.X_ne_zero, or_self, not_false_eq_true]
  rintro ⟨a, ha⟩
  have ha' := congrArg f ha
  simp only [map_mul, map_ofNat, hsig, hz, zero_mul] at ha'
  exact mul_ne_zero two_ne_zero hp ha'

#print axioms originalWireZ_not_dvd_quadratic_Y_linear

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalWireBase
end
