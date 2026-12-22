import D5GeoActualCartanCentralTjurinaFormalBox
import D5GeoActualCartanCentralTjurinaFormalAxisTail

/-! The box in the canonical polynomial-to-formal map is exactly
the three iterated axis filters, not a new ambient model. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Weyl.CentralTjurina
universe u
variable (K : Type u) [Field K]

theorem boxBound_read (d : Fin 3 →₀ ℕ) :
    d ≤ boxBound ↔ d 2 ≤ 2 ∧ d 1 ≤ 3 ∧ d 0 ≤ 0 := by
  constructor
  · intro h
    change ∀ i : Fin 3, d i ≤ boxBound i at h
    exact ⟨by simpa [boxBound, yDegree, zDegree, Finsupp.single_apply] using h 2,
      by simpa [boxBound, yDegree, zDegree, Finsupp.single_apply] using h 1,
      by simpa [boxBound, yDegree, zDegree, Finsupp.single_apply] using h 0⟩
  · rintro ⟨h2, h1, h0⟩
    change ∀ i : Fin 3, d i ≤ boxBound i
    intro i
    fin_cases i
    · simpa [boxBound, yDegree, zDegree, Finsupp.single_apply] using h0
    · simpa [boxBound, yDegree, zDegree, Finsupp.single_apply] using h1
    · simpa [boxBound, yDegree, zDegree, Finsupp.single_apply] using h2

set_option linter.unusedSimpArgs false in
theorem polynomialInclusion_box_eq_filters (f : Formal K) :
    polynomialInclusion K (box K f) =
      formalAxisLow 2 2 (formalAxisLow 1 3 (formalAxisLow 0 0 f)) := by
  apply MvPowerSeries.ext
  intro d
  change MvPolynomial.coeff d (MvPowerSeries.trunc' K boxBound f) = _
  rw [MvPowerSeries.coeff_trunc', boxBound_read, formalAxisLow_coeff,
    formalAxisLow_coeff, formalAxisLow_coeff]
  by_cases h2 : d 2 ≤ 2 <;> by_cases h1 : d 1 ≤ 3 <;> by_cases h0 : d 0 ≤ 0 <;>
    simp [h2, h1, h0]

#print axioms boxBound_read
#print axioms polynomialInclusion_box_eq_filters
end HigherReconstruction.D5Contact.Formal.Geometry.Weyl.CentralTjurina
