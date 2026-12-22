import D5ActualSpecOpenPresentation
import D5ActualAtlasFinitePrincipalIntersections

/-! Every nonempty intersection of an actually given principal
pair atlas is realized by one literal Spec localization in a
chart of that intersection. This provides concrete patch data;
no global IsAffineOpen import is used. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open scoped BigOperators
universe u v

def nativeActualFiniteSpecOfPrincipalAtlas
    {X : Scheme.{u}} {I : Type v} (U : I → X.Opens) (A : I → CommRingCat.{u})
    (j : ∀ i, Spec (A i) ⟶ X) [∀ i, IsOpenImmersion (j i)]
    (opens : ∀ i, U i = (j i).opensRange)
    (d : ∀ a b : I, A a) (pre : ∀ a b, j a ⁻¹ᵁ U b = PrimeSpectrum.basicOpen (d a b))
    (s : Finset I) (hs : s.Nonempty) :
    NativeActualSpecOpenPresentation (nativeAtlasFiniteIntersection U s) := by
  let a : I := hs.choose
  have ha : a ∈ s := hs.choose_spec
  have r : nativeAtlasFiniteIntersection U s ≤ (j a).opensRange :=
    (nativeAtlasFiniteIntersection_le U ha).trans (le_of_eq (opens a))
  have h : j a ⁻¹ᵁ nativeAtlasFiniteIntersection U s = PrimeSpectrum.basicOpen (∏ i ∈ s, d a i) :=
    nativeAtlasFiniteIntersection_preimage_eq_principal (j a) U s (d a) (fun b _ => pre a b)
  exact nativeActualSpecOpenPresentation_of_principal_preimage (j a) (nativeAtlasFiniteIntersection U s) r _ h

#print axioms nativeActualFiniteSpecOfPrincipalAtlas
end HigherReconstruction.D5ActualAffine
end
