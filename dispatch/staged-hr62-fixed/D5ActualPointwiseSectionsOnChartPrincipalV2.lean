import D5ActualPrincipalCoverSectionLocalization
import D5ActualPrincipalTrivializingRefinement
import D5ActualAtlasFiniteIntersectionTFiniteProjective
import D5ActualMarkedBasisFromChartProjections

/-! An actual pointwise frame on one affine chart supplies the
specified module localization on every literal principal subopen
used by the marked j/p gluing. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u v
variable {X : Scheme.{u}} {T : X.Modules} {I : Type v} {A : I → CommRingCat.{u}}

theorem nativeActualAtlasBasic_modLocalizes_of_pointwise
    (κ : ∀ j : I, Spec (A j) ⟶ X) [∀ j : I, IsOpenImmersion (κ j)]
    (point : ∀ j, NativeActualTPointwiseSplit T (κ j).opensRange)
    (b : Σ j : I, A j) :
    NativeActualModuleLocalizes (κ b.1).opensRange (nativeActualAtlasBasicOpen κ b)
      (nativeActualChartBasicOpen_le (κ b.1) b.2) T (nativeActualAtlasBasicPowers κ b) := by
  classical
  let j := κ b.1
  let F := (nativeOriginalChart_exists_finitePrincipalFrames j T (point b.1)).some
  let J := {y : PrimeSpectrum (A b.1) // y ∈ F.chosen}
  letI : Fintype J := inferInstance
  letI : DecidableEq J := Classical.decEq J
  exact nativeActualPrincipalSectionLocalization_of_trivializingCover j T
    (fun i : J => nativeActualChartBasicOpen j (F.coeff i)) F.coeff
    (fun i => nativeActualChartBasicOpen_le j (F.coeff i))
    (fun i => nativeActualChartBasicOpen_preimage j (F.coeff i))
    F.cover (fun i => Fin (F.rank i)) F.frame (nativeActualAtlasBasicOpen κ b) b.2
    (nativeActualChartBasicOpen_le j b.2) (nativeActualChartBasicOpen_preimage j b.2)

#print axioms nativeActualAtlasBasic_modLocalizes_of_pointwise
end HigherReconstruction.D5ActualAffine
end
