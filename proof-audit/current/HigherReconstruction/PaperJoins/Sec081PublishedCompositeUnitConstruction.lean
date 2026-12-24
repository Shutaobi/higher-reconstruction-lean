import HigherReconstruction.PaperJoins.Sec081ActualNativeOldTwoTensorEndExactCanonicalPull
import D5ActualIndependentOldChosenBundlePullbackUnits
import D5ActualRelativeSectionUnitCanonicalComposite
import D5ActualPublishedEndAsNativeAlgEquiv
import D5ActualCechIsoDirectImageUnit

/-! Define the published old-to-completed unit from the very same
two native tensor units and the two fixed actual scheme isomorphisms.
The pure tensor End map is then the canonical lift for THIS unit.
The old graph's entire named action, not just e₀, is preserved. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMArcManuscriptCoordinates
open HROriginalKMIndependentOldRawAtlas HROriginalSecondSixthGlue
open HROriginalKMSixArcGlued HROriginalKMSixArcToOld
open HROriginalKMSixCompletedGlued HROriginalKMSixCompletedToArc
open HROriginalPublishedIndependentArc HROriginalPublishedIndependentCompleted
universe u
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 220000
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i^2 = -1)
variable (U : (independentOldRawScheme K).Modules)
variable (T₁ : (originalSixArcGlued K c).Modules)
variable (T : (publishedIndependentCompleted K c i hi).Modules)
variable (η₁ : NativeActualRelativeSectionUnit (originalSixArcToOld K c) (nativeD5IndependentOldTransportedBundle K U) T₁)
variable (η₂ : NativeActualRelativeSectionUnit (originalSixCompletedToArc K c i hi) T₁ (nativeD5PublishedBundleAsNative K c i hi T))

theorem nativeActualOldTensorPublishedCompositeMap81 :
    (nativeToPublishedIndependentCompleted K c i hi).inv ≫ (originalSixCompletedToArc K c i hi ≫ originalSixArcToOld K c ≫ (nativeToIndependentOldRawIso K).hom) =
      publishedIndependentCompletedToArc K c i hi ≫ publishedIndependentArcToOld K c i hi := by
  rw [←nativeToPublishedIndependentCompleted_reads_old K c i hi,
    ←Category.assoc,Iso.inv_hom_id,Category.id_comp]

def nativeD5PublishedOldToCompletedUnitOfItsOwnTwoTensors81 :
    NativeActualRelativeSectionUnit (publishedIndependentCompletedToArc K c i hi ≫ publishedIndependentArcToOld K c i hi) U T :=
  nativeActualOldTensorPublishedCompositeMap81 K c i hi ▸
    ((nativeD5IndependentOldCompletedSectionUnit K c U T₁ η₁ i hi (nativeD5PublishedBundleAsNative K c i hi T) η₂).alongComposite
      (nativeActualModuleDirectImageSectionUnit (nativeToPublishedIndependentCompleted K c i hi).inv T))

/-- The standard ordinary pullback universal properties of the SAME
four component units give canonicality of exactly the constructed
published unit. No identifying equation between distinct η's. -/
theorem nativeD5PublishedOldToCompletedUnitOfItsOwnTwoTensors_isCanonical81
    (hc₀ : (nativeActualBundleTransportIsoUnit (nativeToIndependentOldRawIso K) U).IsCanonicalPullbackUnit)
    (hc₁ : η₁.IsCanonicalPullbackUnit) (hc₂ : η₂.IsCanonicalPullbackUnit)
    (hc₃ : (nativeActualModuleDirectImageSectionUnit (nativeToPublishedIndependentCompleted K c i hi).inv T).IsCanonicalPullbackUnit) :
    (nativeD5PublishedOldToCompletedUnitOfItsOwnTwoTensors81 K c i hi U T₁ T η₁ η₂).IsCanonicalPullbackUnit := by
  let η₀ := nativeActualBundleTransportIsoUnit (nativeToIndependentOldRawIso K) U
  let η₃ := nativeActualModuleDirectImageSectionUnit (nativeToPublishedIndependentCompleted K c i hi).inv T
  let η₀₁ := nativeD5IndependentOldArcSectionUnit K c U T₁ η₁
  let η₀₁₂ := nativeD5IndependentOldCompletedSectionUnit K c U T₁ η₁ i hi (nativeD5PublishedBundleAsNative K c i hi T) η₂
  have h₀₁ : η₀₁.IsCanonicalPullbackUnit := η₀.alongComposite_isCanonicalPullbackUnit η₁ hc₀ hc₁
  have h₀₁₂ : η₀₁₂.IsCanonicalPullbackUnit := η₀₁.alongComposite_isCanonicalPullbackUnit η₂ h₀₁ hc₂
  exact NativeActualRelativeSectionUnit.transport_isCanonicalPullbackUnit
    (nativeActualOldTensorPublishedCompositeMap81 K c i hi) (η₀₁₂.alongComposite η₃)
    (η₀₁₂.alongComposite_isCanonicalPullbackUnit η₃ h₀₁₂ hc₃)

#print axioms nativeActualOldTensorPublishedCompositeMap81
#print axioms nativeD5PublishedOldToCompletedUnitOfItsOwnTwoTensors_isCanonical81
end HigherReconstruction.D5ActualAffine
end
