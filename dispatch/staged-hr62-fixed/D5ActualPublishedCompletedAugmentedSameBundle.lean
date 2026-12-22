import D5ActualPublishedCompletedIsoCechFixture
import D5ActualPublishedCompletedCechOverlap
import D5ActualCechAugmentedAfterFlatCompletion
import D5ActualOriginalSixLocalizedFaces

/-! Bring the actual native augmented row back to the same chosen
published sheaf. The six opens, ordinary End map and contraction
scalars are all those of the checked comparison, and the base
change here is identity over the completed contraction ring. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalPublishedIndependentCompleted HROriginalKMSixCompletedContraction
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

theorem nativeD5PublishedCompletedAugmented_of_same_native
    (T : (publishedIndependentCompleted K c i hi).Modules)
    (point : ∀ a, NativeActualTPointwiseSplit T (nativeD5PublishedCompletedOrderedAtlas K c i hi a))
    (pointN : ∀ a, NativeActualTPointwiseSplit (nativeD5PublishedBundleAsNative K c i hi T)
      (nativeD5CompletedSixOrderedAtlas K c i hi a))
    (aug : nativeActualOriginalAugmentedRow
      (nativeD5CompletedSixLocalizedFaces K c i hi (nativeD5PublishedBundleAsNative K c i hi T) pointN)
      (nativeActualContractionGammaHom (originalSixCompletedContraction K c i hi))) :
    nativeActualOriginalAugmentedRow (nativeD5PublishedCompletedCechFaces K c i hi T point)
      (nativeActualContractionGammaHom (publishedIndependentCompletedContraction K c i hi)) := by
  let U := nativeD5CompletedSixOrderedAtlas K c i hi
  let g := (nativeToPublishedIndependentCompleted K c i hi).inv
  let a := nativeActualContractionGammaHom (publishedIndependentCompletedContraction K c i hi)
  let P := nativeD5CompletedSixLocalizedFaces K c i hi (nativeD5PublishedBundleAsNative K c i hi T) pointN
  let C := nativeD5PublishedCompletedInverseIsoCech K c i hi T
  have eqv (V : Fin 6 → (publishedIndependentCompleted K c i hi).Opens)
      (hV : V = nativeActualInverseAtlas g U)
      (Q : NativeActualCechLocalizedFaces V T)
      (ov : ∀ s t : Intersection 6 0,
        NativeOriginalAtlasOverlapData T (nativeActualCechZeroOpen V s) (nativeActualCechZeroOpen V t)) :
      nativeActualOriginalAugmentedRow Q a := by
    subst V
    exact C.actualInverseAugmented_after_flat_completion P Q aug
      (nativeD5CompletedSixOrderedAtlas_cover K c i hi) ov
  exact eqv (nativeD5PublishedCompletedOrderedAtlas K c i hi)
    (funext (nativeD5PublishedCompletedAtlas_eq_inverseNative K c i hi))
    (nativeD5PublishedCompletedCechFaces K c i hi T point)
    (nativeD5PublishedCompletedCechZeroOverlap K c i hi T point)

#print axioms nativeD5PublishedCompletedAugmented_of_same_native
end HigherReconstruction.D5ActualAffine
end
