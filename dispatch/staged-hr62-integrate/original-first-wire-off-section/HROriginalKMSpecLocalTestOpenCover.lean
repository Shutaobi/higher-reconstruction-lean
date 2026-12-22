import Mathlib.AlgebraicGeometry.Gluing

/-! A morphism from the spectrum of a local ring factors through a
single member of a genuine open cover. We use the closed point,
not just the generic point or set-theoretic inclusion at a point. -/
open AlgebraicGeometry CategoryTheory
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMSpecLocalTestOpenCover
universe u v

theorem specLocalTest_factors_openCover {A : Type u} [CommRing A] [IsLocalRing A]
    {Y : Scheme.{u}} (C : Scheme.OpenCover.{v} Y)
    (f : Spec (CommRingCat.of A) ⟶ Y) :
    ∃ a : C.I₀, ∃ g : Spec (CommRingCat.of A) ⟶ C.X a, g ≫ C.f a = f := by
  let x : Spec (CommRingCat.of A) := IsLocalRing.closedPoint A
  let a := C.idx (f.base x)
  letI : IsOpenImmersion (C.f a) := C.map_prop a
  have hclosed : x ∈ f ⁻¹ᵁ (C.f a).opensRange := by
    change f.base x ∈ Set.range (C.f a).base
    exact C.covers (f.base x)
  have htop : f ⁻¹ᵁ (C.f a).opensRange = ⊤ :=
    (IsLocalRing.closedPoint_mem_iff _).mp hclosed
  have h : Set.range f.base ⊆ Set.range (C.f a).base := by
    rintro _ ⟨y, rfl⟩
    change y ∈ f ⁻¹ᵁ (C.f a).opensRange
    rw [htop]
    exact TopologicalSpace.Opens.mem_top _
  exact ⟨a, IsOpenImmersion.lift (C.f a) f h, IsOpenImmersion.lift_fac _ _ _⟩

#print axioms specLocalTest_factors_openCover
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMSpecLocalTestOpenCover
