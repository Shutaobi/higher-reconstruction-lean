import D5ActualOriginalOldPuBaseDilation

/-! Homogeneity of the literal old symmetric functions in the five
ordered roots; their original finite subset index is unchanged. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open scoped BigOperators
universe u
variable (K : Type u) [Field K]

theorem originalOldPuBaseDilation_sigma (s : Kˣ) (n : ℕ) :
    originalOldPuBaseDilation K s (oldUSigma K n) =
      (MvPolynomial.C (s : K) : OldUBase K)^n * oldUSigma K n := by
  let t : OldUBase K := MvPolynomial.C (s : K)
  unfold oldUSigma
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro J hJ
  have hcard : J.card = n := (Finset.mem_powersetCard.mp hJ).2
  simp only [map_prod, originalOldPuBaseDilation_root]
  change (∏ j ∈ J, t * oldURoot K j) = t^n * (∏ j ∈ J, oldURoot K j)
  rw [Finset.prod_mul_distrib, Finset.prod_const, hcard]

#print axioms originalOldPuBaseDilation_sigma
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
