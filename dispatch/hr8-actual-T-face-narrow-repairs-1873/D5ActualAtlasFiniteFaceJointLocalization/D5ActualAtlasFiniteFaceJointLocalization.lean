import D5ActualNestedPrincipalTSections
import D5ActualSectionsEndQCLocalization

/-! A nonempty actual finite Čech intersection restricts to a
larger intersection by localizing its original coordinate and
section rings at one and the same, explicitly read denominator. -/
noncomputable section

namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open scoped BigOperators
universe u v
variable {X : Scheme.{u}} {I : Type v} {A : CommRingCat.{u}}

def nativeActualFiniteFaceSubmonoid
    (U : I → X.Opens) (s t : Finset I) {anchor : I} (ha : anchor ∈ s)
    (j : Spec A ⟶ X) [IsOpenImmersion j] (sameChart : U anchor = j.opensRange)
    (d : I → A) (principal : ∀ i ∈ s, j ⁻¹ᵁ (U i) = PrimeSpectrum.basicOpen (d i)) :
    Submonoid (chartRing (nativeAtlasFiniteIntersection U s)) :=
  Submonoid.powers ((nativeActualPrincipalOpenRingIso j (nativeAtlasFiniteIntersection U s)
    (∏ i ∈ s, d i) ((nativeAtlasFiniteIntersection_le U ha).trans (le_of_eq sameChart))
    (nativeActualFiniteIntersection_preimage_eq_principal j U s d principal)).inv
    (algebraMap A (Localization.Away (∏ i ∈ s, d i)) (∏ i ∈ t, d i)))

theorem nativeActualFiniteFace_jointLocalization
    (U : I → X.Opens) (s t : Finset I) {anchor : I} (ha : anchor ∈ s) (h : s ⊆ t)
    (j : Spec A ⟶ X) [IsOpenImmersion j] (sameChart : U anchor = j.opensRange)
    (d : I → A) (principal : ∀ i ∈ t, j ⁻¹ᵁ (U i) = PrimeSpectrum.basicOpen (d i))
    (T : X.Modules) (pointT : NativeActualTPointwiseSplit T (U anchor)) :
    let W := nativeAtlasFiniteIntersection U s
    let Z := nativeAtlasFiniteIntersection U t
    let hZW : Z ≤ W := nativeAtlasFiniteIntersection_subset U h
    let S := nativeActualFiniteFaceSubmonoid U s t ha j sameChart d (fun i hi => principal i (h hi))
    NativeActualRingLocalizes W Z hZW S ∧ NativeActualModuleLocalizes W Z hZW T S := by
  let W := nativeAtlasFiniteIntersection U s
  let Z := nativeAtlasFiniteIntersection U t
  let a := ∏ i ∈ s, d i
  let b := ∏ i ∈ t, d i
  have hW0 : W ≤ U anchor := nativeAtlasFiniteIntersection_le U ha
  have hW : W ≤ j.opensRange := hW0.trans (le_of_eq sameChart)
  have hZ : Z ≤ W := nativeAtlasFiniteIntersection_subset U h
  have readW : j ⁻¹ᵁ W = PrimeSpectrum.basicOpen a :=
    nativeActualFiniteIntersection_preimage_eq_principal j U s d (fun i hi => principal i (h hi))
  have readZ : j ⁻¹ᵁ Z = PrimeSpectrum.basicOpen b :=
    nativeActualFiniteIntersection_preimage_eq_principal j U t d principal
  exact ⟨nativeActualNestedPrincipalOpenRing_localizes j W Z a b hW hZ readW readZ,
    nativeActualNestedPrincipalOpenSections_localizes_of_pointwiseFrames j T W Z a b hW hZ
      readW readZ (pointT.onSubopen hW0)⟩

#print axioms nativeActualFiniteFaceSubmonoid
#print axioms nativeActualFiniteFace_jointLocalization
end HigherReconstruction.D5ActualAffine
end
