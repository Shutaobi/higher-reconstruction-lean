import Mathlib.AlgebraicGeometry.Gluing

/-! Two no-fetch compactness arguments: a finite source atlas, and the
principal basis of the same affine target. No general scheme
quasi-compactness typeclass is used. -/
open AlgebraicGeometry CategoryTheory
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMCompactPreimages
universe u v

theorem isCompact_preimage_of_finite_cover {X Y : Scheme.{u}} {I : Type v} [Finite I]
    (X₀ : I → Scheme.{u}) (j : ∀ a, X₀ a ⟶ X) (f : X ⟶ Y)
    (covers : ∀ x : X, ∃ (a : I) (z : X₀ a), (j a).base z = x)
    (U : Set Y) (H : ∀ a, IsCompact ((j a ≫ f).base ⁻¹' U)) :
    IsCompact (f.base ⁻¹' U) := by
  have he : f.base ⁻¹' U = ⋃ a, (j a).base '' ((j a ≫ f).base ⁻¹' U) := by
    ext x
    constructor
    · intro hx
      obtain ⟨a, z, hz⟩ := covers x
      refine Set.mem_iUnion.mpr ⟨a, z, ?_, hz⟩
      change (j a ≫ f).base z ∈ U
      rw [Scheme.comp_base_apply, hz]
      exact hx
    · intro hx
      obtain ⟨a, z, hz, hz'⟩ := Set.mem_iUnion.mp hx
      change f.base x ∈ U
      rw [← hz', ← Scheme.comp_base_apply]
      exact hz
  rw [he]
  exact isCompact_iUnion fun a => (H a).image (j a).base.hom.continuous

theorem isCompact_preimage_of_spec_principal {R : Type u} [CommRing R] {X : Type v}
    [TopologicalSpace X] (f : X → PrimeSpectrum R)
    (H : ∀ d : R, IsCompact (f ⁻¹' (PrimeSpectrum.basicOpen d).1))
    {U : Set (PrimeSpectrum R)} (hU : IsOpen U) (hC : IsCompact U) :
    IsCompact (f ⁻¹' U) := by
  classical
  let I := {d : R // (PrimeSpectrum.basicOpen d).1 ⊆ U}
  let V (a : I) := (PrimeSpectrum.basicOpen a.1).1
  have hcover : U ⊆ ⋃ a, V a := by
    intro x hx
    obtain ⟨_, ⟨d, rfl⟩, hd, hsub⟩ :=
      PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hx hU
    exact Set.mem_iUnion.mpr ⟨⟨d, hsub⟩, hd⟩
  obtain ⟨t, ht⟩ := hC.elim_finite_subcover V (fun _ => PrimeSpectrum.isOpen_basicOpen) hcover
  have hu : f ⁻¹' U = ⋃ a ∈ t, f ⁻¹' V a := by
    ext x
    constructor
    · intro hx
      obtain ⟨a, ha⟩ := Set.mem_iUnion.mp (ht hx)
      obtain ⟨ha', hxa⟩ := Set.mem_iUnion.mp ha
      exact Set.mem_iUnion.mpr ⟨a, Set.mem_iUnion.mpr ⟨ha', hxa⟩⟩
    · intro hx
      obtain ⟨a, ha⟩ := Set.mem_iUnion.mp hx
      obtain ⟨_, hxa⟩ := Set.mem_iUnion.mp ha
      exact a.2 hxa
  rw [hu]
  exact t.isCompact_biUnion (fun a _ => H a.1)

#print axioms isCompact_preimage_of_finite_cover
#print axioms isCompact_preimage_of_spec_principal
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMCompactPreimages
