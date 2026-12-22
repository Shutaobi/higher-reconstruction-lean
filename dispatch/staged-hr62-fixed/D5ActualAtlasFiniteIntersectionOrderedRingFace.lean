import D5ActualAtlasFiniteIntersectionRingLocalization

/-! For a genuine ordered face s ⊆ t with s nonempty, an anchor of s
serves both intersections. The exact map of actual structure section
rings in that face is localization, at the image of the t-denominator. -/
noncomputable section

namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open scoped BigOperators
universe u v

theorem nativeActualFiniteIntersection_ringFace_localizes
    {X : Scheme.{u}} {I : Type v} {A : CommRingCat.{u}}
    (U : I → X.Opens) (s t : Finset I) {anchor : I} (hs : anchor ∈ s) (h : s ⊆ t)
    (j : Spec A ⟶ X) [IsOpenImmersion j] (sameChart : U anchor = j.opensRange)
    (d : I → A) (principal : ∀ i ∈ t, j ⁻¹ᵁ (U i) = PrimeSpectrum.basicOpen (d i)) :
    let W := nativeAtlasFiniteIntersection U s
    let Z := nativeAtlasFiniteIntersection U t
    letI : Algebra (X.presheaf.obj (op W)) (X.presheaf.obj (op Z)) :=
      (X.presheaf.map (homOfLE (nativeAtlasFiniteIntersection_subset U h)).op).hom.toAlgebra
    IsLocalization.Away
      ((nativeActualFiniteIntersectionRingIso U s hs j sameChart d
          (fun i hi => principal i (h hi))).inv
        (algebraMap A (Localization.Away (∏ i ∈ s, d i)) (∏ i ∈ t, d i)))
      (X.presheaf.obj (op Z)) :=
  nativeActualNestedPrincipalOpenRing_localizes j
    (nativeAtlasFiniteIntersection U s) (nativeAtlasFiniteIntersection U t)
    (∏ i ∈ s, d i) (∏ i ∈ t, d i)
    ((nativeAtlasFiniteIntersection_le U hs).trans (le_of_eq sameChart))
    (nativeAtlasFiniteIntersection_subset U h)
    (nativeAtlasFiniteIntersection_preimage_eq_principal j U s d (fun i hi => principal i (h hi)))
    (nativeAtlasFiniteIntersection_preimage_eq_principal j U t d principal)

#print axioms nativeActualFiniteIntersection_ringFace_localizes
end HigherReconstruction.D5ActualAffine
end
