import D5ActualContractionPrincipalPushFromActualAffineCut
import D5ActualCompletedTopSectionsPrincipal

/-! Specialize the principal-cut theorem to the exact six completed
charts of the manuscript's original contraction. No refresh of the
same chart atlas is introduced. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry
open HigherReconstruction.D5Contact.Formal.Geometry.Affine
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMSixCompletedGlued HROriginalKMSixCompletedGlueTriple HROriginalKMSixCompletedContraction
open HROriginalKMSixCompletedPairPrincipal HROriginalKMSixArcPairPrincipal
open HROriginalKMOriginalArcChartCompletedRings
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

private abbrev nativeD5CompletedPrincipalSectionModule
    (T : (originalSixCompletedGlued K c i hi).Modules) :
    Module (Local.BaseRing c) (NativeActualGlobalSections T) :=
  nativeActualGlobalSectionBaseModule (nativeActualContractionGammaHom
    (originalSixCompletedContraction K c i hi)) T

theorem nativeD5CompletedEndPush_bijective_of_original_principal_cut
    (T : (originalSixCompletedGlued K c i hi).Modules)
    (point : ∀ s, NativeActualTPointwiseSplit T (nativeD5CompletedSixOrderedAtlas K c i hi s))
    (e : Local.BaseRing c)
    (k : Spec (CommRingCat.of (Localization.Away e)) ⟶ originalSixCompletedGlued K c i hi)
    [IsOpenImmersion k]
    (cut : (originalSixCompletedContraction K c i hi) ⁻¹ᵁ (PrimeSpectrum.basicOpen e) = k.opensRange)
    (scalar : k ≫ originalSixCompletedContraction K c i hi = Spec.map
      (CommRingCat.ofHom (algebraMap (Local.BaseRing c) (Localization.Away e))))
    (fp : letI := nativeD5CompletedPrincipalSectionModule K c i hi T
      Module.FinitePresentation (Local.BaseRing c) (NativeActualGlobalSections T)) :
    let a := nativeActualContractionGammaHom (originalSixCompletedContraction K c i hi)
    letI : Algebra (Local.BaseRing c) (End T) := nativeActualGlobalEndBaseAlgebra a T
    letI : Module (Local.BaseRing c) (NativeActualGlobalSections T) := nativeActualGlobalSectionBaseModule a T
    Function.Bijective (RegularPair.localized (P := End T) (T := Module.End (Local.BaseRing c) (NativeActualGlobalSections T))
      e (nativeActualGlobalEndPush a T).toLinearMap) := by
  let R := CommRingCat.of (Local.BaseRing c)
  let π := originalSixCompletedContraction K c i hi
  let A (s : Fin 6) := CommRingCat.of
    (secondCompletedArcTensor c (originalSixSurfaceWhole K (nativeD5SixChartIndex s)) i hi)
  let j (s : Fin 6) : Spec (A s) ⟶ originalSixCompletedGlued K c i hi :=
    originalSixCompletedIncl K c i hi (nativeD5SixChartIndex s)
  letI : ∀ s, IsOpenImmersion (j s) :=
    fun s => originalSixCompletedIncl_open K c i hi (nativeD5SixChartIndex s)
  let b (s : Fin 6) : R ⟶ A s :=
    CommRingCat.ofHom (completedTargetToSecondArcTensor c (originalSixSurfaceWhole K (nativeD5SixChartIndex s)) i hi)
  exact nativeActualContractionEndPush_bijective_of_affine_principal_cut π T e A j
    (nativeD5CompletedSixOrderedAtlas_cover K c i hi) b
    (fun s => originalSixCompletedContraction_reads K c i hi (nativeD5SixChartIndex s))
    (fun r s => originalSixCompletedPairFstDen K c (nativeD5SixChartIndex r) (nativeD5SixChartIndex s) i hi)
    (nativeD5CompletedSixPair_preimage K c i hi) point k cut scalar fp

#print axioms nativeD5CompletedEndPush_bijective_of_original_principal_cut
end HigherReconstruction.D5ActualAffine
end
