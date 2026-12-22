import D5ActualOriginalWireQuadraticCoefficientNondivisibility
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Prime.Lemmas

/-! The actual old Wire constant has only unit square divisors.
This uses the literal leading Zhat and the literal linear
coefficient, without a Gauss lemma or a change of base model. -/
noncomputable section

namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalWireBase

open Polynomial

universe u
variable (K : Type u) [Field K] [CharZero K]

omit [CharZero K] in
private theorem originalWireQuadraticY_degree_le :
    (originalTargetQuadraticConst K).natDegree ≤ 2 := by
  rw [originalTargetQuadraticConst_Y_expansion K]
  refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
  · refine (natDegree_C_mul_le _ _).trans ?_
    rw [natDegree_X_pow]
  · refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · refine (natDegree_C_mul_le _ _).trans ?_
      rw [natDegree_X]
      decide
    · rw [natDegree_C]
      decide

theorem originalTargetQuadraticConst_square_dvd_forces_unit (d : Polynomial (Coeff K))
    (h : d * d ∣ originalTargetQuadraticConst K) : IsUnit d := by
  let e := originalWireCoeffPolynomialOverCartan K
  have hprime' : Prime (e (z K)) := by
    rw [originalWireCoeffPolynomialOverCartan_reads_Z K]
    exact Polynomial.prime_X
  have hprime : Prime (z K) := (MulEquiv.prime_iff e).mp hprime'
  have hlq := originalTargetQuadraticConst_leadingCoeff K
  have hq : originalTargetQuadraticConst K ≠ 0 := by
    intro hz
    rw [hz, leadingCoeff_zero] at hlq
    exact hprime.ne_zero hlq.symm
  obtain ⟨a, ha⟩ := h
  have hn : d * d * a ≠ 0 := fun hz => hq (ha.trans hz)
  have hdd : d * d ≠ 0 := left_ne_zero_of_mul hn
  have hd : d ≠ 0 := left_ne_zero_of_mul hdd
  have ha' : a ≠ 0 := right_ne_zero_of_mul hn
  have hlead : z K = (d.leadingCoeff * d.leadingCoeff) * a.leadingCoeff := by
    rw [← hlq, ha, leadingCoeff_mul, leadingCoeff_mul]
  have hu : IsUnit d.leadingCoeff :=
    (hprime.irreducible.isUnit_or_isUnit (hlead.trans (mul_assoc _ _ _))).elim
      id isUnit_of_mul_isUnit_left
  by_cases hdeg : d.natDegree = 0
  · have he : d = C d.leadingCoeff := by
      simpa only [Polynomial.leadingCoeff, hdeg] using (eq_C_of_natDegree_eq_zero hdeg)
    rw [he]
    exact hu.map Polynomial.C
  · have hnDeg := originalWireQuadraticY_degree_le K
    rw [ha, natDegree_mul hdd ha', natDegree_mul hd hd] at hnDeg
    have hdeg_a : a.natDegree = 0 := by omega
    have he : a = C a.leadingCoeff := by
      simpa only [Polynomial.leadingCoeff, hdeg_a] using (eq_C_of_natDegree_eq_zero hdeg_a)
    have hza : z K ∣ a.leadingCoeff := by
      obtain ⟨u, hunit⟩ := hu.mul hu
      refine ⟨(↑(u⁻¹) : Coeff K), ?_⟩
      rw [hlead, ← hunit]
      calc
        a.leadingCoeff = a.leadingCoeff * ((↑u : Coeff K) * ↑(u⁻¹)) := by simp
        _ = ((↑u : Coeff K) * a.leadingCoeff) * ↑(u⁻¹) := by ring
    exfalso
    apply originalWireZ_not_dvd_quadratic_Y_linear K
    rw [ha, he, Polynomial.coeff_mul_C]
    exact dvd_mul_of_dvd_right hza _

#print axioms originalTargetQuadraticConst_square_dvd_forces_unit

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalWireBase
end
