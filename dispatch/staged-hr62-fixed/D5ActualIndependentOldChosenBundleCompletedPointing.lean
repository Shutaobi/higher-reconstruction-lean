import D5ActualIndependentOldChosenBundleScalars
import D5ActualOriginalRawChosenBundleCompletedPointed

/-! The complete pointed statement on the actual independently
glued old model. No competitor, dense-reads certificate, comparison
isomorphism or arbitrary old contraction is supplied by the caller.
Only the specified U and its true pullback/Čech fixtures remain. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMArcManuscriptCoordinates
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5ActualAffine
open GenericDoubleRoot Weyl Singular ChartLift Cech
open Moment.Transfer.GeometryMap.Reduction
open KMOverlap.UniversalSixth
open HROriginalKMIndependentOldRawAtlas HROriginalSecondSixthGlue
open HROriginalKMSixArcGlued HROriginalKMSixArcToOld HROriginalKMSixCompletedGlued HROriginalKMSixCompletedToArc
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)
variable (U : (independentOldRawScheme K).Modules)
variable (T₁ : (originalSixArcGlued K c).Modules)
variable (T₂ : (originalSixCompletedGlued K c i hi).Modules)
variable (η₁ : NativeActualRelativeSectionUnit (originalSixArcToOld K c) (nativeD5IndependentOldTransportedBundle K U) T₁)
variable (η₂ : NativeActualRelativeSectionUnit (originalSixCompletedToArc K c i hi) T₁ T₂)
variable (aff₁ : η₁.AffineLocalTensorInput) (aff₂ : η₂.AffineLocalTensorInput)
variable (point₁ : ∀ a, NativeActualTPointwiseSplit T₁ (nativeD5ArcSixOrderedAtlas K c a))
variable (point₂ : ∀ a, NativeActualTPointwiseSplit T₂ (nativeD5CompletedSixOrderedAtlas K c i hi a))

variable (point₀ : ∀ a, NativeActualTPointwiseSplit (nativeD5IndependentOldTransportedBundle K U)
    (nativeD5OriginalSixOrderedAtlas K a))
variable (augmented : nativeActualOriginalAugmentedRow
    (nativeD5OriginalSixLocalizedFaces K (nativeD5IndependentOldTransportedBundle K U) point₀)
    (nativeActualContractionGammaHom (nativeD5SixToActualCartan K)))

def nativeD5IndependentOldChosenBundleCompletedEndHom : End U →+* End T₂ :=
  nativeD5OriginalRawChosenBundleCompletedEndHom K c i hi
    (independentOldRawClosureCandidate K) (independentOldRawDense K)
    (independentOldRawDense_same_ambient K) (independentOldRawCandidateDense_faithful K)
    U T₁ T₂ η₁ η₂ aff₁ aff₂ point₀ point₁ point₂ augmented

def nativeD5IndependentOldChosenBundleCompletedPointed :=
  nativeD5OriginalRawChosenBundleCompletedPointed K c i hi
    (independentOldRawClosureCandidate K) (independentOldRawDense K)
    (independentOldRawDense_same_ambient K) (independentOldRawCandidateDense_faithful K)
    (independentOldRawWireProjection K) U T₁ T₂ η₁ η₂ aff₁ aff₂ point₀ point₁ point₂ augmented
    (independentOldRawWireProjection_over_polynomial K)

#print axioms nativeD5IndependentOldChosenBundleCompletedEndHom
#print axioms nativeD5IndependentOldChosenBundleCompletedPointed
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMArcManuscriptCoordinates
end
