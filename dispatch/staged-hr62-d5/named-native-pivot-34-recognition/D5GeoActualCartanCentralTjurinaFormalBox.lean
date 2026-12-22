import D5GeoActualCartanCentralTjurinaRecognition
import Mathlib.RingTheory.MvPowerSeries.Trunc

/-! The exact Lean 4.24 box truncation (0,3,2) suffices to
construct the formal-series read into this same Tjurina ring. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Weyl.CentralTjurina
universe u
variable (K : Type u) [Field K]

abbrev Formal := MvPowerSeries (Fin 3) K

def polynomialInclusion : Raw K →+* Formal K := MvPolynomial.coeToMvPowerSeries.ringHom

def boxBound : Fin 3 →₀ ℕ := yDegree 3 + zDegree 2

def box : Formal K →+ Raw K := MvPowerSeries.trunc' K boxBound

private theorem y_le_box (n : ℕ) (h : n ≤ 3) : yDegree n ≤ boxBound := by
  simpa [boxBound, yDegree, zDegree, Finsupp.single_le_iff, Finsupp.single_apply] using h

private theorem z_le_box (n : ℕ) (h : n ≤ 2) : zDegree n ≤ boxBound := by
  simpa [boxBound, yDegree, zDegree, Finsupp.single_le_iff, Finsupp.single_apply] using h

set_option linter.unusedSimpArgs false in
theorem coefficients_agree_of_box (p q : Raw K)
    (h : ∀ d : Fin 3 →₀ ℕ, d ≤ boxBound → MvPolynomial.coeff d p = MvPolynomial.coeff d q) :
    coefficients K p = coefficients K q := by
  have h0 := h 0 (zero_le _)
  have h1 := h (yDegree 1) (y_le_box 1 (by decide))
  have h2 := h (yDegree 2) (y_le_box 2 (by decide))
  have h3 := h (yDegree 3) (y_le_box 3 (by decide))
  have h4 := h (zDegree 1) (z_le_box 1 (by decide))
  have h5 := h (zDegree 2) (z_le_box 2 (by decide))
  funext j
  fin_cases j <;> simp [coefficients, h0, h1, h2, h3, h4, h5]

variable [CharZero K]

def formalTjurinaRead : Formal K →+* Ring K where
  toFun f := mk K (box K f)
  map_one' := by simp [box]
  map_zero' := by simp
  map_add' f g := by simp
  map_mul' f g := by
    change mk K (box K (f * g)) = mk K (box K f) * mk K (box K g)
    rw [← map_mul, actualTjurina_mk_eq_iff_coefficients]
    apply coefficients_agree_of_box K
    intro d h
    change MvPolynomial.coeff d (MvPowerSeries.trunc' K boxBound (f * g)) = _
    rw [MvPowerSeries.coeff_trunc', if_pos h]
    exact MvPowerSeries.coeff_mul_eq_coeff_trunc'_mul_trunc' boxBound f g h

theorem formalTjurinaRead_on_polynomial (p : Raw K) :
    formalTjurinaRead K (polynomialInclusion K p) = mk K p := by
  change mk K (box K (polynomialInclusion K p)) = mk K p
  rw [actualTjurina_mk_eq_iff_coefficients]
  apply coefficients_agree_of_box K
  intro d h
  change MvPolynomial.coeff d (MvPowerSeries.trunc' K boxBound (polynomialInclusion K p)) = _
  simp only [MvPowerSeries.coeff_trunc', if_pos h, polynomialInclusion,
    MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coeff_coe]

theorem formalTjurinaRead_surjective : Function.Surjective (formalTjurinaRead K) := by
  intro x
  obtain ⟨p, hp⟩ := (Ideal.Quotient.mk_surjective (I := jacobianIdeal K)) x
  exact ⟨polynomialInclusion K p, (formalTjurinaRead_on_polynomial K p).trans hp⟩

#print axioms coefficients_agree_of_box
#print axioms formalTjurinaRead_on_polynomial
#print axioms formalTjurinaRead_surjective
end HigherReconstruction.D5Contact.Formal.Geometry.Weyl.CentralTjurina
