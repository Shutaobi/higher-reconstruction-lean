import HigherReconstruction.HR67SameFOriginalClosedFibreAtlas
import HROriginalKMNativePullbackRange

/-! Existence and uniqueness over the same left chart of the actual
ordinary pair. The range test is membership in the actual original
right chart's image; uniqueness uses the actual left open immersion. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMNativeBaseChangeAtlas
open AlgebraicGeometry.Scheme.HROriginalKMNativePullbackRange
universe u
variable {X : Scheme.{u}} [CompactSpace X] {R : CommRingCat.{u}} [IsLocalRing R]
  (f : X ⟶ Spec R) (a b : Fin (nativeSameFFiniteAffineSize X))

theorem nativeSameFOriginalClosedFibrePairLeft_existsUnique_iff
    (y : (nativeSameFOriginalClosedFibreAtlasData f).chart a) :
    (∃! z : newPair (nativeSameFOriginalClosedFibreAtlasData f) a b,
      (newPairLeft (nativeSameFOriginalClosedFibreAtlasData f) a b).base z = y) ↔
    (chartIntoOld (nativeSameFOriginalClosedFibreAtlasData f) a).base y ∈
      Set.range ((nativeSameFFiniteGammaAffineCover X).f b).base := by
  let D := nativeSameFOriginalClosedFibreAtlasData f
  let C := nativeSameFFiniteGammaAffineCover X
  let p : newPair D a b ⟶ D.chart a := newPairLeft D a b
  let q : oldPair (C := C) a b ⟶ C.X a := oldPairLeft (C := C) a b
  letI : IsOpenImmersion p := newPairLeft_open D a b
  letI : IsOpenImmersion q := inferInstance
  have h₁ : Set.range p.base = (D.old a).base ⁻¹' Set.range q.base :=
    nativePullback_range (newPairLeft_cartesian D a b)
  have h₂ : Set.range q.base = (C.f a).base ⁻¹' Set.range (C.f b).base :=
    IsOpenImmersion.range_pullback_fst_of_right (C.f b) (C.f a)
  have h : y ∈ Set.range p.base ↔
      (chartIntoOld D a).base y ∈ Set.range (C.f b).base := by
    calc
      y ∈ Set.range p.base ↔
          y ∈ (D.old a).base ⁻¹' ((C.f a).base ⁻¹' Set.range (C.f b).base) := by
        rw [h₁, h₂]
      _ ↔ _ := by
        change (C.f a).base ((D.old a).base y) ∈ Set.range (C.f b).base ↔ _
        rw [chartIntoOld, Scheme.comp_base_apply]
  change (∃! z : newPair D a b, p.base z = y) ↔
    (chartIntoOld D a).base y ∈ Set.range (C.f b).base
  constructor
  · rintro ⟨z, hz, _⟩
    exact h.mp ⟨z, hz⟩
  · intro hy
    obtain ⟨z, hz⟩ := h.mpr hy
    exact ⟨z, hz, fun w hw => p.isOpenEmbedding.injective (hw.trans hz.symm)⟩

#print axioms nativeSameFOriginalClosedFibrePairLeft_existsUnique_iff
end HigherReconstruction.D5ActualAffine
end
