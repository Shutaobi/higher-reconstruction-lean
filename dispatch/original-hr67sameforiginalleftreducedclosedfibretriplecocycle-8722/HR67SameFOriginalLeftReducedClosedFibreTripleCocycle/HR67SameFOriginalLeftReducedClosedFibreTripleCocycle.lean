import HigherReconstruction.HR67SameFOriginalLeftReducedClosedFibreTripleRotate
import HigherReconstruction.HR67SameFOriginalLeftReducedClosedFibreTripleOrdinaryMono

/-! The cocycle of the same reduced triple is forced by the checked
ordinary triple's cocycle and the actual monic ordinary projection. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMNativeBaseChangeAtlas
universe u
variable {X : Scheme.{u}} [CompactSpace X] {R : CommRingCat.{u}} [IsLocalRing R]
  (f : X ⟶ Spec R) (a b c : Fin (nativeSameFFiniteAffineSize X))

theorem nativeSameFOriginalLeftReducedClosedFibreTriple_rotate_cocycle :
    nativeSameFOriginalLeftReducedClosedFibreTriple_rotate f a b c ≫
      nativeSameFOriginalLeftReducedClosedFibreTriple_rotate f b c a ≫
        nativeSameFOriginalLeftReducedClosedFibreTriple_rotate f c a b = 𝟙 _ := by
  let D := nativeSameFOriginalClosedFibreAtlasData f
  let q₀ := nativeSameFOriginalLeftReducedClosedFibreTriple_toOrdinary f a b c
  let q₁ := nativeSameFOriginalLeftReducedClosedFibreTriple_toOrdinary f b c a
  let q₂ := nativeSameFOriginalLeftReducedClosedFibreTriple_toOrdinary f c a b
  let r₀ := nativeSameFOriginalLeftReducedClosedFibreTriple_rotate f a b c
  let r₁ := nativeSameFOriginalLeftReducedClosedFibreTriple_rotate f b c a
  let r₂ := nativeSameFOriginalLeftReducedClosedFibreTriple_rotate f c a b
  let s₀ := newTripleRotate D a b c
  let s₁ := newTripleRotate D b c a
  let s₂ := newTripleRotate D c a b
  letI : Mono q₀ := nativeSameFOriginalLeftReducedClosedFibreTriple_toOrdinary_mono f a b c
  have h₀ : r₀ ≫ q₁ = q₀ ≫ s₀ := nativeSameFOriginalLeftReducedClosedFibreTriple_rotate_toOrdinary f a b c
  have h₁ : r₁ ≫ q₂ = q₁ ≫ s₁ := nativeSameFOriginalLeftReducedClosedFibreTriple_rotate_toOrdinary f b c a
  have h₂ : r₂ ≫ q₀ = q₂ ≫ s₂ := nativeSameFOriginalLeftReducedClosedFibreTriple_rotate_toOrdinary f c a b
  have h : s₀ ≫ s₁ ≫ s₂ = 𝟙 _ := newTripleRotate_cocycle D a b c
  change r₀ ≫ r₁ ≫ r₂ = 𝟙 _
  apply (cancel_mono q₀).mp
  calc
    (r₀ ≫ r₁ ≫ r₂) ≫ q₀ = r₀ ≫ (r₁ ≫ (r₂ ≫ q₀)) := by simp only [Category.assoc]
    _ = r₀ ≫ (r₁ ≫ (q₂ ≫ s₂)) := by rw [h₂]
    _ = r₀ ≫ ((r₁ ≫ q₂) ≫ s₂) := by rw [Category.assoc]
    _ = r₀ ≫ ((q₁ ≫ s₁) ≫ s₂) := by rw [h₁]
    _ = (r₀ ≫ q₁) ≫ (s₁ ≫ s₂) := by simp only [Category.assoc]
    _ = (q₀ ≫ s₀) ≫ (s₁ ≫ s₂) := by rw [h₀]
    _ = q₀ := by rw [Category.assoc, h, Category.comp_id]
    _ = (𝟙 _) ≫ q₀ := (Category.id_comp q₀).symm

#print axioms nativeSameFOriginalLeftReducedClosedFibreTriple_rotate_cocycle
end HigherReconstruction.D5ActualAffine
end
