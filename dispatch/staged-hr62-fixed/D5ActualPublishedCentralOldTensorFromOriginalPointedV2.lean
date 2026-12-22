import D5ActualPublishedCentralOldTensorEndEquiv

/-! Instantiate the common-kernel comparison with the already checked
pointed map on the actual old U. Do not choose a second old End map,
a second published bundle, or a second time-cut target. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry
open HigherReconstruction.D5Contact.Formal.Geometry.Affine
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalPublishedIndependentCompleted HROriginalPublishedCentralCut
open HROriginalKMIndependentOldRawAtlas HROriginalSecondSixthGlue
open HROriginalKMSixArcGlued HROriginalKMSixArcToOld HROriginalKMSixCompletedToArc
open HROriginalKMArcManuscriptCoordinates ChartLift Moment.Transfer.GeometryMap.Reduction
open scoped TensorProduct
universe u
attribute [local instance] centralAlg
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)
variable (U : (independentOldRawScheme K).Modules)
variable (T₁ : (originalSixArcGlued K c).Modules)
variable (T : (publishedIndependentCompleted K c i hi).Modules)
variable {T' : (publishedCompletedCentralSurface K c i hi).Modules}
variable (η₁ : NativeActualRelativeSectionUnit (originalSixArcToOld K c)
  (nativeD5IndependentOldTransportedBundle K U) T₁)
variable (η₂ : NativeActualRelativeSectionUnit (originalSixCompletedToArc K c i hi)
  T₁ (nativeD5PublishedBundleAsNative K c i hi T))
variable (aff₁ : η₁.AffineLocalTensorInput) (aff₂ : η₂.AffineLocalTensorInput)
variable (point₀ : ∀ a, NativeActualTPointwiseSplit (nativeD5IndependentOldTransportedBundle K U)
  (nativeD5OriginalSixOrderedAtlas K a))
variable (point₁ : ∀ a, NativeActualTPointwiseSplit T₁ (nativeD5ArcSixOrderedAtlas K c a))
variable (point₂ : ∀ a, NativeActualTPointwiseSplit (nativeD5PublishedBundleAsNative K c i hi T)
  (nativeD5CompletedSixOrderedAtlas K c i hi a))
variable (augmented : nativeActualOriginalAugmentedRow
  (nativeD5OriginalSixLocalizedFaces K (nativeD5IndependentOldTransportedBundle K U) point₀)
  (nativeActualContractionGammaHom (nativeD5SixToActualCartan K)))
variable (cut : NativeD5PublishedActualCentralMarkedTimeCut K c i hi T T')

def nativeD5PublishedCentralOldTensor_from_originalPointed :=
  nativeD5PublishedCentralOldTensorEndEquiv K c i hi
    (nativeD5IndependentOldChosenBundleCompletedPointed K c i hi U T₁
      (nativeD5PublishedBundleAsNative K c i hi T) η₁ η₂ aff₁ aff₂ point₁ point₂ point₀ augmented) cut

theorem nativeD5PublishedCentralOldTensor_from_originalPointed_reads (x : End U) :
    letI : Algebra (Ambient K) (End U) := nativeD5IndependentOldAmbientEndAlgebraForTime K U i
    letI : Algebra (Local.BaseRing c) (End T) :=
      nativeActualGlobalEndBaseAlgebra (nativeD5PublishedCompletedGammaForTimeCut K c i hi) T
    letI : Algebra (Local.BaseRing c) (End (nativeD5PublishedBundleAsNative K c i hi T)) :=
      nativeD5CompletedNativeEndAlgebra K c i hi T
    letI : Algebra (centralRing K) (End T') :=
      nativeActualGlobalEndBaseAlgebra (nativeD5PublishedCentralGamma K c i hi) T'
    nativeD5PublishedCentralOldTensor_from_originalPointed K c i hi U T₁ T η₁ η₂ aff₁ aff₂
      point₀ point₁ point₂ augmented cut ((1 : centralRing K) ⊗ₜ[Ambient K] x) =
    cut.red ((nativeD5PublishedEndAsNativeAlgEquiv K c i hi T).symm
      (nativeD5IndependentOldChosenBundleCompletedEndHom K c i hi U T₁
        (nativeD5PublishedBundleAsNative K c i hi T) η₁ η₂ aff₁ aff₂ point₁ point₂ point₀ augmented x)) :=
  nativeD5PublishedCentralOldTensorEndEquiv_reads K c i hi
    (nativeD5IndependentOldChosenBundleCompletedPointed K c i hi U T₁
      (nativeD5PublishedBundleAsNative K c i hi T) η₁ η₂ aff₁ aff₂ point₁ point₂ point₀ augmented) cut x

#print axioms nativeD5PublishedCentralOldTensor_from_originalPointed
#print axioms nativeD5PublishedCentralOldTensor_from_originalPointed_reads
end HigherReconstruction.D5ActualAffine
end
