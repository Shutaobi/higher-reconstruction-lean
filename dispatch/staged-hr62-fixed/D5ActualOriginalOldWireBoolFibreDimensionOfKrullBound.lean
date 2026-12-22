import D5ActualIndependentOldWireResidueFibreDimension
import Mathlib.Order.KrullDimension

/-! The precise arithmetic input to the actual old residue-fibre bound.
The numerical upper bound is the literal two-variable theorem over the
same residue field (Stacks 00OP). Counterexamples to the project's
actual height lemma give a strict four-point series in that spectrum. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Height
universe u

theorem actualPolynomialFibreDimensionTwo_of_boolKrullDim
    (F : Type u) [Field F]
    (hF : Order.krullDim (PrimeSpectrum (MvPolynomial Bool F)) ≤
      ((2 : ℕ) : WithBot ℕ∞)) :
    ActualPolynomialFibreDimensionTwo F := by
  intro P hP
  rintro ⟨t, ht, htP, s, hs, hst, r, hr, _, hrs⟩
  let p₀ : PrimeSpectrum (MvPolynomial Bool F) := ⟨r, hr⟩
  let p₁ : PrimeSpectrum (MvPolynomial Bool F) := ⟨s, hs⟩
  let p₂ : PrimeSpectrum (MvPolynomial Bool F) := ⟨t, ht⟩
  let p₃ : PrimeSpectrum (MvPolynomial Bool F) := ⟨P, hP⟩
  have h01 : p₀ < p₁ := (PrimeSpectrum.asIdeal_lt_asIdeal p₀ p₁).mp hrs
  have h12 : p₁ < p₂ := (PrimeSpectrum.asIdeal_lt_asIdeal p₁ p₂).mp hst
  have h23 : p₂ < p₃ := (PrimeSpectrum.asIdeal_lt_asIdeal p₂ p₃).mp htP
  let c : LTSeries (PrimeSpectrum (MvPolynomial Bool F)) :=
    ⟨3, ![p₀, p₁, p₂, p₃], by
      intro i
      fin_cases i
      · exact h01
      · exact h12
      · exact h23⟩
  have bad : ((3 : ℕ) : WithBot ℕ∞) ≤ ((2 : ℕ) : WithBot ℕ∞) :=
    (Order.LTSeries.length_le_krullDim c).trans hF
  exact (by decide : ¬ (3 : ℕ) ≤ 2) (Nat.cast_le.mp bad)

#print axioms actualPolynomialFibreDimensionTwo_of_boolKrullDim
end HigherReconstruction.D5Contact.Formal.Geometry.Height
end
