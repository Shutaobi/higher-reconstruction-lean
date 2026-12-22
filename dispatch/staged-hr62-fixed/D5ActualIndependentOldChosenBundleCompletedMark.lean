import D5ActualIndependentOldChosenBundleScalars
import D5ActualOriginalRawChosenBundleMarkEndpoint

/-! The given old O-summand's projector is the one whose actual
image is marked on the independently glued old model's completion.
The proof uses the old U's own original pointwise frame data and
the two true units of its stated pullbacks. -/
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

variable (frames : NativeActualTPointwiseSplit U (⊤ : (independentOldRawScheme K).Opens))
variable (augmented : nativeActualOriginalAugmentedRow
    (nativeD5OriginalSixLocalizedFaces K (nativeD5IndependentOldTransportedBundle K U)
      (nativeD5OriginalTransportedBundle_pointwiseSix K (nativeToIndependentOldRawIso K) frames))
    (nativeActualContractionGammaHom (nativeD5SixToActualCartan K)))

def nativeD5IndependentOldChosenBundleCompletedMark :=
  nativeD5OriginalRawChosenBundleCompletedMark K c i hi
    (independentOldRawClosureCandidate K) (independentOldRawDense K)
    (independentOldRawDense_same_ambient K) (independentOldRawCandidateDense_faithful K)
    U frames T₁ T₂ η₁ η₂ aff₁ aff₂ point₁ point₂ augmented

#print axioms nativeD5IndependentOldChosenBundleCompletedMark
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMArcManuscriptCoordinates
end
