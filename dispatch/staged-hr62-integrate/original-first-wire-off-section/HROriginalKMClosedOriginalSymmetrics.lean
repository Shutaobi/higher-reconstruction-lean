import D5GeoKMUniversalSixthActualPolynomial

/-! Vanishing of the literal five-root symmetric expressions after
all ordered roots are zero; valid for either original first chart. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open scoped BigOperators
universe u
variable {K R : Type u} [Field K] [CommRing R]

theorem originalSymmetrics_map_zero (f : OldUBase K →+* R)
    (h : ∀ j, f (oldURoot K j) = 0) {n : ℕ} (hn : 0 < n) :
    f (oldUSigma K n) = 0 := by
  rw [oldUSigma, map_sum]
  apply Finset.sum_eq_zero
  intro J hJ
  rw [map_prod]
  have hc : J.card = n := (Finset.mem_powersetCard.mp hJ).2
  have hpos : 0 < J.card := hc.symm ▸ hn
  obtain ⟨j,hj⟩ := Finset.card_pos.mp hpos
  exact Finset.prod_eq_zero hj (h j)

#print axioms originalSymmetrics_map_zero
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
