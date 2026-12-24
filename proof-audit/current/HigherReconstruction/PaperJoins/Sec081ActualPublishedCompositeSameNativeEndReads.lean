import HigherReconstruction.PaperJoins.Sec081ActualNativeOldTwoTensorEndExactCanonicalPull
import HigherReconstruction.PaperJoins.Sec081ActualUnitEndReadCompose
import HigherReconstruction.PaperJoins.Sec081PublishedCompositeUnitConstruction
import D5ActualIndependentOldChosenBundlePullbackUnits
import D5ActualBundleTransportIsoUnitEndAction
import D5ActualCechIsoDirectImageUnitEndRead
import D5ActualPublishedEndAsNativeAlgEquiv
import D5ActualRelativeSectionUnitCanonicalComposite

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

variable (aff₁ : η₁.AffineLocalTensorInput) (aff₂ : η₂.AffineLocalTensorInput)
variable (point₀ : ∀ a, NativeActualTPointwiseSplit (nativeD5IndependentOldTransportedBundle K U) (nativeD5OriginalSixOrderedAtlas K a))
variable (point₁ : ∀ a, NativeActualTPointwiseSplit T₁ (nativeD5ArcSixOrderedAtlas K c a))
variable (point₂ : ∀ a, NativeActualTPointwiseSplit (nativeD5PublishedBundleAsNative K c i hi T) (nativeD5CompletedSixOrderedAtlas K c i hi a))
variable (augmented : nativeActualOriginalAugmentedRow
  (nativeD5OriginalSixLocalizedFaces K (nativeD5IndependentOldTransportedBundle K U) point₀)
  (nativeActualContractionGammaHom (nativeD5SixToActualCartan K)))

theorem nativeD5PublishedOldPointedEndEqualsItsOwnCompositeCanonicalMap81
    (hc₁ : η₁.IsCanonicalPullbackUnit) (hc₂ : η₂.IsCanonicalPullbackUnit)
    (hc : (nativeD5PublishedOldToCompletedUnitOfItsOwnTwoTensors81 K c i hi U T₁ T η₁ η₂).IsCanonicalPullbackUnit)
    (x : End U) :
    letI : Algebra (Local.BaseRing c) (End T) := nativeActualGlobalEndBaseAlgebra
      (nativeActualContractionGammaHom (publishedIndependentCompletedContraction K c i hi)) T
    letI := nativeD5CompletedNativeEndAlgebra K c i hi T
    (nativeD5PublishedEndAsNativeAlgEquiv K c i hi T).symm
      (nativeD5IndependentOldChosenBundleCompletedEndHom K c i hi U T₁ (nativeD5PublishedBundleAsNative K c i hi T) η₁ η₂ aff₁ aff₂ point₁ point₂ point₀ augmented x) =
    (nativeD5PublishedOldToCompletedUnitOfItsOwnTwoTensors81 K c i hi U T₁ T η₁ η₂).originalCanonicalEndRingHom81 hc x := by
  letI : Algebra (Local.BaseRing c) (End T) := nativeActualGlobalEndBaseAlgebra
    (nativeActualContractionGammaHom (publishedIndependentCompletedContraction K c i hi)) T
  letI := nativeD5CompletedNativeEndAlgebra K c i hi T
  let η₀ := nativeActualBundleTransportIsoUnit (nativeToIndependentOldRawIso K) U
  let η₃ := nativeActualModuleDirectImageSectionUnit (nativeToPublishedIndependentCompleted K c i hi).inv T
  let η := nativeD5PublishedOldToCompletedUnitOfItsOwnTwoTensors81 K c i hi U T₁ T η₁ η₂
  let f₀ := (nativeActualBundleTransportAlongIso (nativeToIndependentOldRawIso K)).map x
  let f₁ := η₁.originalCanonicalEndRingHom81 hc₁ f₀
  let f₂ := η₂.originalCanonicalEndRingHom81 hc₂ f₁
  let f := (nativeActualTransportEndEquiv (nativeToPublishedIndependentCompleted K c i hi) T).symm f₂
  let W₂₀ := nativeD5IndependentOldCompletedSectionUnit K c U T₁ η₁ i hi (nativeD5PublishedBundleAsNative K c i hi T) η₂
  let unit := W₂₀.alongComposite η₃
  have r0 : ActualUnitEndRead81 η₀ x f₀ :=
    fun W z => nativeActualBundleTransportIsoUnit_reads_end (nativeToIndependentOldRawIso K) U W x z
  have r1 : ActualUnitEndRead81 η₁ f₀ f₁ :=
    fun W z => η₁.originalCanonicalLiftOfEnd_reads81 hc₁ f₀ W z
  have r2 : ActualUnitEndRead81 η₂ f₁ f₂ :=
    fun W z => η₂.originalCanonicalLiftOfEnd_reads81 hc₂ f₁ W z
  have r3 : ActualUnitEndRead81 η₃ f₂ f := by
    intro W z
    exact nativeActualDirectImageSectionUnit_reads_recoveredEnd (nativeToPublishedIndependentCompleted K c i hi) T f₂ W z
  have r01 := actualUnitEndReadAlongComposite81 η₀ η₁ x f₀ f₁ r0 r1
  have r012 : ActualUnitEndRead81 W₂₀ x f₂ :=
    actualUnitEndReadAlongComposite81 (η₀.alongComposite η₁) η₂ x f₁ f₂ r01 r2
  have r0123 : ActualUnitEndRead81 unit x f :=
    actualUnitEndReadAlongComposite81 W₂₀ η₃ x f₂ f r012 r3
  have read : ActualUnitEndRead81 η x f :=
    actualUnitEndReadTransport81 (nativeActualOldTensorPublishedCompositeMap81 K c i hi) unit x f r0123
  have equal := actualUnitEndReadDeterminesSameCanonicalMap81 η hc x f read
  change (nativeActualTransportEndEquiv (nativeToPublishedIndependentCompleted K c i hi) T).symm
    (nativeD5IndependentOldChosenBundleCompletedEndHom K c i hi U T₁
      (nativeD5PublishedBundleAsNative K c i hi T) η₁ η₂ aff₁ aff₂ point₁ point₂ point₀ augmented x) = _
  exact (congrArg (nativeActualTransportEndEquiv (nativeToPublishedIndependentCompleted K c i hi) T).symm
    (nativeD5ActualOriginalTwoTensorEndIsItsOwnCanonicalPull81 K c i hi U T₁ (nativeD5PublishedBundleAsNative K c i hi T) η₁ η₂ aff₁ aff₂
      point₀ point₁ point₂ augmented hc₁ hc₂ x)).trans equal

#print axioms nativeD5PublishedOldPointedEndEqualsItsOwnCompositeCanonicalMap81
end HigherReconstruction.D5ActualAffine
end
