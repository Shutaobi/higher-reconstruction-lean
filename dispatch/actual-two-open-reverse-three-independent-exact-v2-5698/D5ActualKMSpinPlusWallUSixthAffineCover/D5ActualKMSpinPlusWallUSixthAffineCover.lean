import D5ActualKMSpinPlusWallUSixthBase
import HROriginalKMPrincipalRingScheme

/-! Restricting the old U affine leg to its actual P_uH does
not remove a point outside the other (reciprocal) standard chart. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
universe u
variable (K : Type u) [Field K]

theorem actualKMSpinPlusWallUSixthAffine_cover
    (x : PrimeSpectrum (Polynomial (ActualKMSpinPlusWallBase K))) :
    x ∈ PrimeSpectrum.basicOpen (Polynomial.X : Polynomial (ActualKMSpinPlusWallBase K)) ∨
      x ∈ PrimeSpectrum.basicOpen (actualKMSpinPlusWallUSixthDenom K) := by
  let P := Polynomial (ActualKMSpinPlusWallBase K)
  change (Polynomial.X : P) ∉ x.asIdeal ∨ actualKMSpinPlusWallUSixthDenom K ∉ x.asIdeal
  by_cases hx : (Polynomial.X : P) ∈ x.asIdeal
  · right
    intro hd
    let q : P →+* P ⧸ x.asIdeal := Ideal.Quotient.mk x.asIdeal
    have h0 : q Polynomial.X = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hx
    have h1 : q (actualKMSpinPlusWallUSixthDenom K) = 1 :=
      actualKMSpinPlusWallUSixthDenom_read_one K q h0
    have hd0 : q (actualKMSpinPlusWallUSixthDenom K) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hd
    have hone : q 1 = 0 := (map_one q).trans (h1.symm.trans hd0)
    have ht : (1 : P) ∈ x.asIdeal := Ideal.Quotient.eq_zero_iff_mem.mp hone
    apply x.isPrime.ne_top
    apply top_unique
    intro a _
    exact (mul_one a) ▸ (x.asIdeal.mul_mem_left a ht)
  · exact Or.inl hx

#print axioms actualKMSpinPlusWallUSixthAffine_cover
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
