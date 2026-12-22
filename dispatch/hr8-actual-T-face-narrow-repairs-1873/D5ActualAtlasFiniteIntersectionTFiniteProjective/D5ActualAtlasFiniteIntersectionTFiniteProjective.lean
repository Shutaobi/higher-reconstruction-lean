import D5ActualChartPrincipalCoverFiniteProjective
import D5ActualAtlasFiniteAffineIntersections

/-! The finite projectivity inputs for the original Cech End slots
use the same T on the actual nonempty finite intersections. A chart
principal presentation gives the original inclusion into X, and
does not erase the local comparison with T on X. -/
noncomputable section

namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open scoped BigOperators
universe u v
variable {X : Scheme.{u}}

def NativeActualTPointwiseSplit (T : X.Modules) (U : X.Opens) : Prop :=
  ∀ x : X, x ∈ U →
    ∃ (V : X.Opens) (_ : V ≤ U) (_ : x ∈ V) (n : ℕ),
      Nonempty (NativeActualChartFreeRetract T V (Fin n))

theorem NativeActualTPointwiseSplit.onSubopen {T : X.Modules} {U W : X.Opens}
    (P : NativeActualTPointwiseSplit T U) (h : W ≤ U) : NativeActualTPointwiseSplit T W := by
  intro x hx
  obtain ⟨V,_hV,hxV,n,⟨F⟩⟩ := P x (h hx)
  exact ⟨W ⊓ V, inf_le_left, ⟨hx,hxV⟩, n, ⟨F.onSubopen inf_le_right⟩⟩

theorem nativeActualFiniteIntersection_T_finiteProjective
    {I : Type v} {A : CommRingCat.{u}} (T : X.Modules)
    (U : I → X.Opens) (s : Finset I) {anchor : I} (ha : anchor ∈ s)
    (j : Spec A ⟶ X) [IsOpenImmersion j] (sameChart : U anchor = j.opensRange)
    (d : I → A) (principal : ∀ i ∈ s, j ⁻¹ᵁ (U i) = PrimeSpectrum.basicOpen (d i))
    (pointT : NativeActualTPointwiseSplit T (U anchor)) :
    let W := nativeAtlasFiniteIntersection U s
    Module.Finite (chartRing W) (chartSections W T) ∧
      Module.Projective (chartRing W) (chartSections W T) := by
  let W := nativeAtlasFiniteIntersection U s
  let a := ∏ i ∈ s, d i
  let k := nativeSpecPrincipalImmersion A a ≫ j
  letI : IsOpenImmersion k := by
    dsimp [k]
    infer_instance
  have lo : W ≤ U anchor := nativeAtlasFiniteIntersection_le U ha
  have Wk : k.opensRange = W := nativeActualPrincipalImmersion_range j W a
    (lo.trans (le_of_eq sameChart))
    (nativeAtlasFiniteIntersection_preimage_eq_principal j U s d principal)
  have loc : NativeActualTPointwiseSplit T W := pointT.onSubopen lo
  have locK : NativeActualTPointwiseSplit T k.opensRange := Wk.symm ▸ loc
  let Property (V : X.Opens) : Prop := Module.Finite (chartRing V) (chartSections V T) ∧
    Module.Projective (chartRing V) (chartSections V T)
  have original : Property k.opensRange := nativeActualChart_finiteProjective_of_pointwiseActualFrames k T locK
  have mapped : Property W := Wk ▸ original
  exact mapped

theorem nativeActualAtlasNonemptyFiniteIntersection_T_finiteProjective
    {I : Type v} (T : X.Modules) (U : I → X.Opens) (A : I → CommRingCat.{u})
    (j : ∀ k, Spec (A k) ⟶ X) [∀ k, IsOpenImmersion (j k)]
    (sameChart : ∀ k, U k = (j k).opensRange)
    (d : ∀ k, I → A k)
    (principal : ∀ k i, j k ⁻¹ᵁ (U i) = PrimeSpectrum.basicOpen (d k i))
    (pointT : ∀ k, NativeActualTPointwiseSplit T (U k)) (s : Finset I) (hs : s.Nonempty) :
    let W := nativeAtlasFiniteIntersection U s
    Module.Finite (chartRing W) (chartSections W T) ∧
      Module.Projective (chartRing W) (chartSections W T) := by
  obtain ⟨k,hk⟩ := hs
  exact nativeActualFiniteIntersection_T_finiteProjective T U s hk (j k) (sameChart k) (d k)
    (fun i _ => principal k i) (pointT k)

#print axioms NativeActualTPointwiseSplit.onSubopen
#print axioms nativeActualFiniteIntersection_T_finiteProjective
#print axioms nativeActualAtlasNonemptyFiniteIntersection_T_finiteProjective
end HigherReconstruction.D5ActualAffine
end
