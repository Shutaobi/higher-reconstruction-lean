import D5ActualOriginalWireQuadraticDiscriminant
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset

/-! None of the five factors of the actual old Wire discriminant
vanishes: in the already checked Cartan polynomial tower each has
unit coefficient in the literal Zhat degree one. -/
open scoped BigOperators
noncomputable section

namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalWireBase

open HROriginalKMOriginalCartanBase

universe u
variable (K : Type u) [Field K] [CharZero K]

theorem originalTargetQuadraticConst_Y_discriminant_ne_zero :
    ((originalTargetQuadraticConst K).coeff 1) ^ 2 -
        4 * (originalTargetQuadraticConst K).coeff 2 * (originalTargetQuadraticConst K).coeff 0 ≠ 0 := by
  rw [originalTargetQuadraticConst_Y_discriminant K]
  refine mul_ne_zero (by norm_num) (Finset.prod_ne_zero_iff.mpr ?_)
  intro j _
  let e := originalWireCoeffPolynomialOverCartan K
  have hroot : e (root K j) = Polynomial.C (MvPolynomial.X j) :=
    MvPolynomial.optionEquivLeft_X_some K (Fin 5) j
  have hz : e (z K) = Polynomial.X := originalWireCoeffPolynomialOverCartan_reads_Z K
  have hread : e (z K + root K j ^ 2) =
      Polynomial.X + Polynomial.C ((MvPolynomial.X j : OriginalParameters K) ^ 2) := by
    simp only [map_add, map_pow, hz, hroot]
  intro h
  have h' := congrArg e h
  rw [hread, map_zero] at h'
  have hc := congrArg (fun a : Polynomial (OriginalParameters K) => a.coeff 1) h'
  exact one_ne_zero (by
    simpa only [Polynomial.coeff_add, Polynomial.coeff_X_one, Polynomial.coeff_C_succ,
      add_zero, Polynomial.coeff_zero] using hc)

#print axioms originalTargetQuadraticConst_Y_discriminant_ne_zero

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalWireBase
end
