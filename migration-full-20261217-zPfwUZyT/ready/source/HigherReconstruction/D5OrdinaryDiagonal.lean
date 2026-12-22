import HigherReconstruction.D5OrdinaryProjection

/-! Infer all four nonzero diagonal entries from the exact low polynomial
identities and the actual inverse substitution, not an assumed matrix. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.OrdinaryProjection
open V Singular OrdinaryLeading
open MvPowerSeries (X C constantCoeff)
variable {K : Type*} [Field K]

theorem diagonal_of_low_polynomials {u₀ : K} (hu₀ : u₀ ≠ 0)
    (a b : V → S K)
    (ha : ∀ j, constantCoeff (a j)=0) (hb : ∀ j, constantCoeff (b j)=0)
    (inverse_right : ∀ j, subAt a ha (subAt b hb (X j)) = X j)
    (quad : MvPolynomial.C u₀ * (lin4 (linearCoefficient (subAt a ha (X x))))^2 =
      MvPolynomial.X x^2)
    (cubic : MvPolynomial.C u₀ * lin3 (linearCoefficient (subAt a ha (X y))) *
        (lin3 (linearCoefficient (subAt a ha (X z))))^2 =
      MvPolynomial.X y * MvPolynomial.X z^2) :
    ∀ j, linearJet (subAt a ha) j j ≠ 0 := by
  obtain ⟨xt,_,_,xx⟩ := square_constraints hu₀ quad
  obtain ⟨yt,_,yy,zt,_,zz⟩ := cubic_constraints hu₀ cubic
  intro j
  cases j
  · intro ht
    have h0 (i : V) : MvPowerSeries.coeff (Finsupp.single t 1) (a i)=0 := by
      rw [← subAt_X a ha i]
      change linearJet (subAt a ha) t i = 0
      cases i
      · exact ht
      · exact yt
      · exact zt
      · exact xt
    have h := congrArg (MvPowerSeries.coeff (Finsupp.single t 1)) (inverse_right t)
    rw [linear_coeff_subAt, MvPowerSeries.coeff_X] at h
    simp [h0] at h
  · exact yy
  · exact zz
  · exact xx

end HigherReconstruction.D5Contact.Formal.OrdinaryProjection
#print axioms HigherReconstruction.D5Contact.Formal.OrdinaryProjection.diagonal_of_low_polynomials
