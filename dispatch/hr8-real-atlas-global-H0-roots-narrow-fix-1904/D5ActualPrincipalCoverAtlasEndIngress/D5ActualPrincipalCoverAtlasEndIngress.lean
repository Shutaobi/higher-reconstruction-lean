import D5ActualPrincipalCoverSectionLocalization
import D5ActualAtlasChartPrincipalEndFamily

/-! Give the actual original atlas End-family its principal module
localization from finite subordinate trivializing opens of the same T.
No other bundle or global trivialization enters this construction. -/
noncomputable section

namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u v w
variable {X : Scheme.{u}} {A : CommRingCat.{u}} {I : Type v} [Fintype I] [DecidableEq I]

def nativeOriginalChartSectionLocalizations_of_trivializingCover
    (j : Spec A ⟶ X) [IsOpenImmersion j] (T : X.Modules)
    (V : I → X.Opens) (a : I → A) (hV : ∀ i, V i ≤ j.opensRange)
    (preV : ∀ i, j ⁻¹ᵁ (V i) = PrimeSpectrum.basicOpen (a i))
    (cover : j.opensRange ≤ ⨆ i, V i)
    (J : I → Type w) [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
    (localFrame : ∀ i, NativeActualChartFreeRetract T (V i) (J i)) :
    NativeOriginalChartSectionLocalizations j T where
  S b := Submonoid.powers ((nativeActualChartRingIso j).inv b)
  ringLoc b := nativeActualPrincipalOpenRing_localizes j (nativeActualChartBasicOpen j b) b
    (nativeActualChartBasicOpen_le j b) (nativeActualChartBasicOpen_preimage j b)
  modLoc b := nativeActualPrincipalSectionLocalization_of_trivializingCover j T V a hV preV cover J localFrame
    (nativeActualChartBasicOpen j b) b (nativeActualChartBasicOpen_le j b) (nativeActualChartBasicOpen_preimage j b)

#print axioms nativeOriginalChartSectionLocalizations_of_trivializingCover
end HigherReconstruction.D5ActualAffine
end
