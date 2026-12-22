import D5ActualAtlasFiniteRingBaseFlat
import D5ActualCechPositiveEndTermsFlat

/-! Supply the original positive endomorphism cochain flatness from
the genuine B-flat affine coordinate charts and the same section
locals on their real intersections. This is flatness of terms, not
exactness of the complex. -/
noncomputable section

namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
universe u
variable {X : Scheme.{u}} {B : CommRingCat.{u}} {m : ℕ}

theorem nativeActualCechPositiveTerms_flat_of_originalPrincipalAtlas
    {T : X.Modules} {U : Fin m → X.Opens} (P : NativeActualCechLocalizedFaces U T)
    (p : X ⟶ Spec B) (A : Fin m → CommRingCat.{u})
    (j : ∀ k, Spec (A k) ⟶ X) [∀ k, IsOpenImmersion (j k)]
    (sameChart : ∀ k, U k = (j k).opensRange)
    (d : ∀ k, Fin m → A k)
    (principal : ∀ k i, j k ⁻¹ᵁ (U i) = PrimeSpectrum.basicOpen (d k i))
    (α : ∀ k, B ⟶ A k) (sq : ∀ k, j k ≫ p = Spec.map (α k))
    (rf : ∀ k, letI : Module B (A k) := Module.compHom (A k) (α k).hom; Module.Flat B (A k))
    (n : ℕ) :
    letI : ∀ s, Module B (NativeActualCechEndSlot U T s) := fun s =>
      nativeActualEndOnOpenBaseModule (nativeActualStructureBaseHom p) (nativeAtlasFiniteIntersection U s) T
    Module.Flat B (Positive m (NativeActualCechEndSlot U T) n) := by
  apply P.positive_actual_EndTerms_flat (nativeActualStructureBaseHom p)
  intro s hs
  obtain ⟨k,hk⟩ := hs
  exact nativeActualFiniteIntersectionStructureRing_flat p U s hk (j k) (sameChart k) (d k)
    (fun i _ => principal k i) (α k) (sq k) (rf k)

#print axioms nativeActualCechPositiveTerms_flat_of_originalPrincipalAtlas
end HigherReconstruction.D5ActualAffine
end
