import HROriginalKMPrincipalRingScheme

/-! Recognize a unit after an actual Spec map factors through the
specified original principal open. No contrapositive schematic
density and no inferred localization of a different ring. -/

open AlgebraicGeometry CategoryTheory
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMPrincipalUnitFromFactor

open HROriginalKMPrincipalRingScheme
universe u
variable {R B T : Type u} [CommRing R] [CommRing B] [CommRing T]
variable (p : R →+* B) (d : R) (e : Localization.Away d ≃+* B)
variable (he : e.toRingHom.comp (algebraMap R (Localization.Away d)) = p)
variable (r : R →+* T)
variable (l : Spec (CommRingCat.of T) ⟶ Spec (CommRingCat.of B))
variable (hl : l ≫ exactSpecMap p = exactSpecMap r)

include he hl in
theorem unit_read_of_native_factor : IsUnit (r d) := by
  by_contra hn
  have hp : Ideal.span ({r d} : Set T) ≠ ⊤ := by
    intro h
    exact hn (Ideal.span_singleton_eq_top.mp h)
  obtain ⟨m, hm, hmle⟩ := Ideal.exists_le_maximal _ hp
  let x : PrimeSpectrum T := ⟨m, hm.isPrime⟩
  have hx : (exactSpecMap r).base x ∈ Set.range (exactSpecMap p).base := by
    refine ⟨l.base x, ?_⟩
    rw [← Scheme.comp_base_apply, hl]
  rw [exactSpec_principalRange p d e he] at hx
  change r d ∉ m at hx
  exact hx (hmle (Ideal.subset_span (by simp)))

#print axioms unit_read_of_native_factor

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMPrincipalUnitFromFactor
