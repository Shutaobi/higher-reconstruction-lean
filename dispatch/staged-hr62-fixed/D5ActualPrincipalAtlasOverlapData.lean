import D5ActualCechZeroOverlapGlue
import D5ActualPrincipalPointwiseFramesAtlasIngress
import D5ActualAtlasFiniteIntersectionTFiniteProjective

/-! The pairwise H⁰ gluing package comes from the actual overlap
in the original X. Its principal localizations restrict the same T;
it is not independent overlap End data. -/
noncomputable section

namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X : Scheme.{u}} {A : CommRingCat.{u}}

def nativeActualPrincipalAtlasOverlapData
    (T : X.Modules) (U V : X.Opens) (j : Spec A ⟶ X) [IsOpenImmersion j]
    (same : U = j.opensRange) (b : A) (readV : j ⁻¹ᵁ V = PrimeSpectrum.basicOpen b)
    (pointT : NativeActualTPointwiseSplit T U) :
    NativeOriginalAtlasOverlapData T U V := by
  let W := U ⊓ V
  have hW : W ≤ j.opensRange := inf_le_left.trans (le_of_eq same)
  have readW : j ⁻¹ᵁ W = PrimeSpectrum.basicOpen b := by
    change j ⁻¹ᵁ U ⊓ j ⁻¹ᵁ V = _
    rw [same, j.preimage_opensRange, readV, top_inf_eq]
  let k := nativeSpecPrincipalImmersion A b ≫ j
  letI : IsOpenImmersion k := by
    dsimp [k]
    infer_instance
  have range : k.opensRange = W := nativeActualPrincipalImmersion_range j W b hW readW
  have localT : NativeActualTPointwiseSplit T W := pointT.onSubopen inf_le_left
  have over : NativeActualTPointwiseSplit T k.opensRange := range.symm ▸ localT
  exact { ring := CommRingCat.of (Localization.Away b)
          j := k
          immersion := inferInstance
          range := range
          locality := nativeOriginalChartSectionLocalizations_of_pointwiseActualFrames k T over }

#print axioms nativeActualPrincipalAtlasOverlapData
end HigherReconstruction.D5ActualAffine
end
