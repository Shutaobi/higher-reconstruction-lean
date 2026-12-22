import D5ActualGlobalStructureScalarRegularCover
import D5ActualCompletedTopSectionsPrincipal
import HROriginalKMPublishedCompletedDyDensity

/-! The actual dy scalar on the native completed chart cover is regular
on the global structure ring. The field-domain check is made only on
the first arc; real completion flatness transfers the cancellation. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry
open HigherReconstruction.D5Contact.Formal.Geometry.Affine
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMSixCompletedContraction HROriginalKMSixCompletedGlued HROriginalKMSixCompletedGlueTriple
open HROriginalKMSixArcPairPrincipal HROriginalKMOriginalArcChartCompletedRings HROriginalPublishedOffDensity
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

theorem nativeD5CompletedGammaDy_mul_injective :
    Function.Injective (fun x : (originalSixCompletedGlued K c i hi).presheaf.obj
        (op (⊤ : (originalSixCompletedGlued K c i hi).Opens)) =>
      nativeActualContractionGammaHom (originalSixCompletedContraction K c i hi) (Local.dy c) * x) := by
  let R := CommRingCat.of (Local.BaseRing c)
  let π := originalSixCompletedContraction K c i hi
  let A (a : Fin 6) := CommRingCat.of
    (secondCompletedArcTensor c (originalSixSurfaceWhole K (nativeD5SixChartIndex a)) i hi)
  let j (a : Fin 6) : Spec (A a) ⟶ originalSixCompletedGlued K c i hi :=
    originalSixCompletedIncl K c i hi (nativeD5SixChartIndex a)
  letI : ∀ a, IsOpenImmersion (j a) := fun a => originalSixCompletedIncl_open K c i hi (nativeD5SixChartIndex a)
  let b (a : Fin 6) : R ⟶ A a :=
    CommRingCat.ofHom (completedTargetToSecondArcTensor c (originalSixSurfaceWhole K (nativeD5SixChartIndex a)) i hi)
  exact nativeActualGlobalStructure_mul_injective_on_chartCover π A j
    (nativeD5CompletedSixOrderedAtlas_cover K c i hi) b
    (fun a => originalSixCompletedContraction_reads K c i hi (nativeD5SixChartIndex a)) (Local.dy c)
    (fun a => originalSixCompletedOffDy_mul_injective c i hi (nativeD5SixChartIndex a)
      (originalSixArc_chart_domain K c (nativeD5SixChartIndex a)))

#print axioms nativeD5CompletedGammaDy_mul_injective
end HigherReconstruction.D5ActualAffine
end
