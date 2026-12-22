import D5ActualCechIsoDirectImageUnit
import D5ActualCechIsoSameScalarRingSquare
import D5ActualCechPullbackFromAffineUnit
import D5ActualPublishedCompletedAtlasFromNative
import D5ActualContractionGammaHomNaturality

/-! The comparison isomorphism from the chosen independent completion
to the native one has the literal same section unit of the given
published bundle and is over the same original contraction ring. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalPublishedIndependentCompleted HROriginalKMSixCompletedContraction
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

abbrev nativeD5PublishedBundleAsNative
    (T : (publishedIndependentCompleted K c i hi).Modules) :=
  (nativeActualBundleTransportAlongIso (nativeToPublishedIndependentCompleted K c i hi)).obj T

theorem nativeD5PublishedCompletedInverseIso_overContraction :
    (nativeToPublishedIndependentCompleted K c i hi).inv ≫ originalSixCompletedContraction K c i hi =
      publishedIndependentCompletedContraction K c i hi := by
  let ε := nativeToPublishedIndependentCompleted K c i hi
  rw [← nativeToPublishedIndependentCompleted_reads_contraction K c i hi, ← Category.assoc]
  exact Iso.inv_hom_id_assoc ε _

def nativeD5PublishedCompletedInverseIsoCech
    (T : (publishedIndependentCompleted K c i hi).Modules) :
    NativeActualCechPullbackData (nativeToPublishedIndependentCompleted K c i hi).inv
      (nativeD5CompletedSixOrderedAtlas K c i hi) (nativeD5PublishedBundleAsNative K c i hi T) T
      (nativeActualContractionGammaHom (originalSixCompletedContraction K c i hi))
      (nativeActualContractionGammaHom (publishedIndependentCompletedContraction K c i hi)) := by
  let ε := nativeToPublishedIndependentCompleted K c i hi
  let a := nativeActualContractionGammaHom (originalSixCompletedContraction K c i hi)
  let b := nativeActualContractionGammaHom (publishedIndependentCompletedContraction K c i hi)
  let B := CommRingCat.of (Local.BaseRing c)
  have square : ε.inv ≫ originalSixCompletedContraction K c i hi =
      publishedIndependentCompletedContraction K c i hi ≫ Spec.map (𝟙 B) := by
    rw [Functor.map_id, Category.comp_id]
    exact nativeD5PublishedCompletedInverseIso_overContraction K c i hi
  have hb (r : B) : ε.inv.appTop.hom (a r) = b r :=
    nativeActualContractionGammaHom_natural (originalSixCompletedContraction K c i hi)
      (publishedIndependentCompletedContraction K c i hi) ε.inv (𝟙 B) square r
  exact NativeActualCechPullbackData.ofAffineUnit (nativeActualModuleDirectImageSectionUnit ε.inv T)
    (fun s _ => nativeActualModuleDirectImageSectionUnit_isoBaseChange ε T
      (nativeAtlasFiniteIntersection (nativeD5CompletedSixOrderedAtlas K c i hi) s))
    (fun s _ => nativeActualIso_sameScalar_ringSquare ε.symm
      (nativeAtlasFiniteIntersection (nativeD5CompletedSixOrderedAtlas K c i hi) s) a b hb)

#print axioms nativeD5PublishedCompletedInverseIso_overContraction
#print axioms nativeD5PublishedCompletedInverseIsoCech
end HigherReconstruction.D5ActualAffine
end
