import D5ActualAtlasChartPrincipalBasis
import D5ActualAtlasFiniteIntersectionRingLocalization

/-! Invert one genuine section on the actual chart that supplies it.
The open is the image of its same-chart principal open, and the map
making it a unit is the literal structure-sheaf restriction. -/
noncomputable section

namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X : Scheme.{u}} {A : CommRingCat.{u}}

abbrev nativeActualChartOwnSectionOpen
    (j : Spec A ⟶ X) [IsOpenImmersion j] (a : X.presheaf.obj (op j.opensRange)) : X.Opens :=
  nativeActualChartBasicOpen j ((nativeActualChartRingIso j).hom a)

theorem nativeActualChartOwnSectionOpen_unit
    (j : Spec A ⟶ X) [IsOpenImmersion j] (a : X.presheaf.obj (op j.opensRange)) :
    IsUnit ((X.presheaf.map (homOfLE
      (nativeActualChartBasicOpen_le j ((nativeActualChartRingIso j).hom a))).op).hom a) := by
  let R : CommRingCat.{u} := X.presheaf.obj (op j.opensRange)
  let e : R ≅ A := nativeActualChartRingIso j
  let c : A := e.hom a
  let W : X.Opens := nativeActualChartBasicOpen j c
  let D : CommRingCat.{u} := X.presheaf.obj (op W)
  let h : W ≤ j.opensRange := nativeActualChartBasicOpen_le j c
  let q : R →+* D := (X.presheaf.map (homOfLE h).op).hom
  letI : Algebra R D := q.toAlgebra
  have aRead : e.inv c = a :=
    congrArg (fun f : R ⟶ R => f a) e.hom_inv_id
  have hl : IsLocalization.Away (e.inv c) D :=
    nativeActualPrincipalOpenRing_localizes j W c h (nativeActualChartBasicOpen_preimage j c)
  rw [aRead] at hl
  letI : IsLocalization.Away a D := hl
  change IsUnit (algebraMap R D a)
  exact IsLocalization.map_units D (⟨a, Submonoid.mem_powers a⟩ : Submonoid.powers a)

theorem nativeActualChartOwnSectionOpen_preimage
    (j : Spec A ⟶ X) [IsOpenImmersion j] (a : X.presheaf.obj (op j.opensRange)) :
    j ⁻¹ᵁ (nativeActualChartOwnSectionOpen j a) = PrimeSpectrum.basicOpen ((nativeActualChartRingIso j).hom a) :=
  nativeActualChartBasicOpen_preimage j ((nativeActualChartRingIso j).hom a)

#print axioms nativeActualChartOwnSectionOpen_unit
#print axioms nativeActualChartOwnSectionOpen_preimage
end HigherReconstruction.D5ActualAffine
end
