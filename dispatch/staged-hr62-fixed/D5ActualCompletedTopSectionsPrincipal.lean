import D5ActualContractionTopSectionsAffineAtlas
import D5ActualInverseSixPrincipalPairPreimages
import HROriginalKMSixCompletedContraction

/-! For the literal completed X_c, the actual section map on a
specified inverse principal open localizes the original Γ(X_c,T).
The six chart rings, their pair localizations and their contraction
maps are the already verified ones, not reselected coordinate rings. -/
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

theorem nativeD5CompletedTopSectionRestrict_localizes
    (T : (originalSixCompletedGlued K c i hi).Modules)
    (point : ∀ a, NativeActualTPointwiseSplit T (nativeD5CompletedSixOrderedAtlas K c i hi a))
    (d : Local.BaseRing c) :
    let π := originalSixCompletedContraction K c i hi
    let R := CommRingCat.of (Local.BaseRing c)
    let W := π ⁻¹ᵁ (PrimeSpectrum.basicOpen d)
    letI : Module R (NativeActualGlobalSections T) :=
      nativeActualGlobalSectionBaseModule (nativeActualContractionGammaHom π) T
    letI : Module R (chartSections W T) := nativeActualContractionSectionModule π W T
    IsLocalizedModule (Submonoid.powers d) (nativeActualContractionTopSectionRestrict π W T) := by
  let R := CommRingCat.of (Local.BaseRing c)
  let π := originalSixCompletedContraction K c i hi
  let A (a : Fin 6) := CommRingCat.of
    (secondCompletedArcTensor c (originalSixSurfaceWhole K (nativeD5SixChartIndex a)) i hi)
  let j (a : Fin 6) : Spec (A a) ⟶ originalSixCompletedGlued K c i hi :=
    originalSixCompletedIncl K c i hi (nativeD5SixChartIndex a)
  letI : ∀ a, IsOpenImmersion (j a) := fun a => originalSixCompletedIncl_open K c i hi (nativeD5SixChartIndex a)
  let b (a : Fin 6) : R ⟶ A a :=
    CommRingCat.ofHom (completedTargetToSecondArcTensor c (originalSixSurfaceWhole K (nativeD5SixChartIndex a)) i hi)
  exact nativeActualContractionTopSectionRestrict_of_finiteAffineAtlas π T
    (nativeD5CompletedSixOrderedAtlas K c i hi) A j (fun _ => rfl)
    (nativeD5CompletedSixOrderedAtlas_cover K c i hi) b
    (fun a => originalSixCompletedContraction_reads K c i hi (nativeD5SixChartIndex a))
    (fun a a' => originalSixCompletedPairFstDen K c (nativeD5SixChartIndex a) (nativeD5SixChartIndex a') i hi)
    (nativeD5CompletedSixPair_preimage K c i hi) point d

#print axioms nativeD5CompletedTopSectionRestrict_localizes
end HigherReconstruction.D5ActualAffine
end
