import D5GeoActualCartanCentralTjurinaQuotientOps
import Mathlib.Tactic.LinearCombination

/-! Multiplication by each actual polynomial variable preserves
the range of the five normal classes. Consequently no polynomial
class in the original quotient is omitted. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Weyl.CentralTjurina
universe u
variable (K : Type u) [Field K] [CharZero K]

theorem normalToQuotient_mul_Y (v : Fin 5 → K) :
    normalToQuotient K v * mk K (Y K) = normalToQuotient K ![0, v 0, v 1, v 2, 0] := by
  simp [normalToQuotient_apply, linearNormal]
  linear_combination
    (mk K (MvPolynomial.C (v 3))) * mk_Y_four_zero K +
    (mk K (MvPolynomial.C (v 4))) * mk_YZ_zero K

theorem normalToQuotient_mul_Z (v : Fin 5 → K) :
    normalToQuotient K v * mk K (Z K) = normalToQuotient K ![0, 0, 0, -4 * v 4, v 0] := by
  have h4 : mk K (MvPolynomial.C (4 : K)) = (4 : Ring K) := by
    simp only [map_ofNat]
  simp [normalToQuotient_apply, linearNormal, h4]
  linear_combination
    (mk K (MvPolynomial.C (v 1)) + mk K (MvPolynomial.C (v 2)) * mk K (Y K) +
      mk K (MvPolynomial.C (v 3)) * mk K (Y K) ^ 2) * mk_YZ_zero K +
    (mk K (MvPolynomial.C (v 4))) * mk_Z_square K

private theorem polynomial_has_normal (p : Raw K) :
    ∃ v, normalToQuotient K v = mk K p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    exact ⟨![a, 0, 0, 0, 0], by simp [normalToQuotient_apply, linearNormal]⟩
  | add a b ha hb =>
    obtain ⟨u, hu⟩ := ha
    obtain ⟨v, hv⟩ := hb
    exact ⟨u + v, by simp only [map_add, hu, hv]⟩
  | mul_X f i hf =>
    obtain ⟨v, hv⟩ := hf
    rw [map_mul, ← hv]
    fin_cases i
    · exact ⟨0, by simp [mk_X_zero]⟩
    · exact ⟨_, (normalToQuotient_mul_Y K v).symm⟩
    · exact ⟨_, (normalToQuotient_mul_Z K v).symm⟩

theorem normalToQuotient_surjective : Function.Surjective (normalToQuotient K) := by
  intro t
  obtain ⟨p, h⟩ := (Ideal.Quotient.mk_surjective (I := jacobianIdeal K)) t
  change mk K p = t at h
  obtain ⟨v, hv⟩ := polynomial_has_normal K p
  exact ⟨v, hv.trans h⟩

#print axioms normalToQuotient_mul_Y
#print axioms normalToQuotient_mul_Z
#print axioms normalToQuotient_surjective
end HigherReconstruction.D5Contact.Formal.Geometry.Weyl.CentralTjurina
