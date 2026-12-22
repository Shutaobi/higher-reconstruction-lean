import D5ActualOriginalWireMonicCartanTower
import Mathlib.Algebra.Polynomial.Degree.Domain

/-! In the already compared old Wire equation, the constant term
for the monic Xhat quadratic is quadratic in the same Yhat and
its leading coefficient is the original Zhat. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalWireBase
open Polynomial
universe u
variable (K : Type u) [Field K]

theorem originalTargetQuadraticConst_Y_expansion :
    originalTargetQuadraticConst K =
      C (z K) * X ^ 2 + (C (2 * sigma K 5) * X +
        C (-(p K) ^ 2 - z K * (s K) ^ 2 - (2 * sigma K 5) * s K)) := by
  let p₀ := p K
  let s₀ := s K
  let z₀ := z K
  let j₀ := 2 * sigma K 5
  change -(C p₀ ^ 2) + (X - C s₀) * (C z₀ * (X + C s₀) + C j₀) =
    C z₀ * X ^ 2 + (C j₀ * X + C (-(p₀) ^ 2 - z₀ * s₀ ^ 2 - j₀ * s₀))
  simp only [map_sub, map_mul, map_pow, map_neg]
  ring

theorem originalTargetQuadraticConst_leadingCoeff :
    (originalTargetQuadraticConst K).leadingCoeff = z K := by
  have hz : z K ≠ 0 := by
    intro h
    have hr := originalWireCoeffPolynomialOverCartan_reads_Z K
    rw [h, map_zero] at hr
    exact X_ne_zero hr.symm
  let g : Polynomial (Coeff K) := C (z K) * X ^ 2
  let l : Polynomial (Coeff K) := C (2 * sigma K 5) * X +
    C (-(p K) ^ 2 - z K * (s K) ^ 2 - (2 * sigma K 5) * s K)
  have hg : g.natDegree = 2 := by
    change (C (z K) * (X : Polynomial (Coeff K)) ^ 2).natDegree = 2
    rw [natDegree_mul (C_ne_zero.mpr hz) (pow_ne_zero _ X_ne_zero),
      natDegree_C, natDegree_pow, natDegree_X]
  have hl : l.natDegree ≤ 1 := by
    change (C (2 * sigma K 5) * X +
      C (-(p K) ^ 2 - z K * (s K) ^ 2 - (2 * sigma K 5) * s K)).natDegree ≤ 1
    apply (natDegree_add_le _ _).trans
    apply max_le
    · exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_X])
    · rw [natDegree_C]
      decide
  have hlt : l.natDegree < g.natDegree := by rw [hg]; omega
  have hd : (g + l).natDegree = 2 :=
    (natDegree_add_eq_left_of_natDegree_lt hlt).trans hg
  have hs : originalTargetQuadraticConst K = g + l :=
    originalTargetQuadraticConst_Y_expansion K
  change (originalTargetQuadraticConst K).coeff (originalTargetQuadraticConst K).natDegree = z K
  rw [hs, hd]
  change (C (z K) * X ^ 2 + (C (2 * sigma K 5) * X +
    C (-(p K) ^ 2 - z K * (s K) ^ 2 - (2 * sigma K 5) * s K))).coeff 2 = z K
  simp [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    Polynomial.coeff_X, Polynomial.coeff_C]

#print axioms originalTargetQuadraticConst_Y_expansion
#print axioms originalTargetQuadraticConst_leadingCoeff
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalWireBase
end
