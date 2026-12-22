import D5ActualPublishedCentralSameBundleFibre
import D5ActualPublishedCentralCechHZero
import D5ActualPublishedCompletedCechFaces
import D5ActualPublishedCompletedTimeOnCech
import D5ActualCechCentralCutAugmented

/-! Actual positive and zero exactness on the ordered inverse six
affines of the true central surface for the same T and its chosen pullback.
No generating statement is inferred from these exact cochains. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalPublishedIndependentCompleted HROriginalPublishedCentralCut Moment.Transfer.GeometryMap.Reduction
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

theorem nativeD5PublishedCentralAugmented_from_same_completed
    (T : (publishedIndependentCompleted K c i hi).Modules)
    (T' : (publishedCompletedCentralSurface K c i hi).Modules)
    (point : ∀ a, NativeActualTPointwiseSplit T (nativeD5PublishedCompletedOrderedAtlas K c i hi a))
    (point' : ∀ a, NativeActualTPointwiseSplit T' (nativeD5PublishedCentralOrderedAtlas K c i hi a))
    (η : NativeActualRelativeSectionUnit (publishedCompletedCentralSurface_toGraph K c i hi) T T')
    (hη : ∀ (s : Finset (Fin 6)), s.Nonempty →
      η.IsActualAffineBaseChange (nativeAtlasFiniteIntersection (nativeD5PublishedCompletedOrderedAtlas K c i hi) s))
    (old : nativeActualOriginalAugmentedRow (nativeD5PublishedCompletedCechFaces K c i hi T point)
      (nativeActualContractionGammaHom (publishedIndependentCompletedContraction K c i hi))) :
    nativeActualOriginalAugmentedRow (nativeD5PublishedCentralInverseCechFaces K c i hi T' point')
      (nativeD5PublishedCentralGamma K c i hi) := by
  letI : Algebra (Local.BaseRing c) (centralRing K) := nativeD5PublishedCentralScalarAlgebra K c
  exact (nativeD5PublishedCentralSameBundleCech K c i hi T T' η hη).actualTimeCutTargetAugmented
    (nativeD5PublishedCompletedCechFaces K c i hi T point)
    (nativeD5PublishedCentralInverseCechFaces K c i hi T' point') (timeMap c) rfl
    (nativeD5PublishedCentralInverseCechCover K c i hi)
    (nativeD5PublishedCentralInverseZeroOverlap K c i hi T' point') old
    (nativeD5PublishedCompletedTime_regularInSameSlots K c i hi T point)

#print axioms nativeD5PublishedCentralAugmented_from_same_completed
end HigherReconstruction.D5ActualAffine
end
