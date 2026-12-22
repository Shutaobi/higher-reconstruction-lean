import D5ActualOriginalSixCompletedPointedActualFlat
import D5ActualBundleTransportAlongIso

/-! Use the original already specified bundle as the native
old sheaf by transporting it along the given original scheme
identification. This input is an isomorphism of the actual schemes,
not a selected chart or an equality only on a dense open. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue HROriginalKMSixArcGlued HROriginalKMSixArcToOld
open HROriginalKMSixCompletedGlued HROriginalKMSixCompletedToArc
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)
variable {X_original : Scheme.{u}}

abbrev nativeD5OriginalTransportedBundle
    (sameOriginal : literalSixChartScheme K ≅ X_original) (U : X_original.Modules) :
    (literalSixChartScheme K).Modules :=
  (nativeActualBundleTransportAlongIso sameOriginal).obj U

def nativeD5OriginalActualCompletedPointed_forChosenBundle
    (ε : literalSixChartScheme K ≅ X_original) (U : X_original.Modules)
    (T₁ : (originalSixArcGlued K c).Modules) (T₂ : (originalSixCompletedGlued K c i hi).Modules)
    (η₁ : NativeActualRelativeSectionUnit (originalSixArcToOld K c) (nativeD5OriginalTransportedBundle K ε U) T₁)
    (η₂ : NativeActualRelativeSectionUnit (originalSixCompletedToArc K c i hi) T₁ T₂)
    (aff₁ : η₁.AffineLocalTensorInput) (aff₂ : η₂.AffineLocalTensorInput)
    (point₀ : ∀ a, NativeActualTPointwiseSplit (nativeD5OriginalTransportedBundle K ε U) (nativeD5OriginalSixOrderedAtlas K a))
    (point₁ : ∀ a, NativeActualTPointwiseSplit T₁ (nativeD5ArcSixOrderedAtlas K c a))
    (point₂ : ∀ a, NativeActualTPointwiseSplit T₂ (nativeD5CompletedSixOrderedAtlas K c i hi a))
    (augmented : nativeActualOriginalAugmentedRow
      (nativeD5OriginalSixLocalizedFaces K (nativeD5OriginalTransportedBundle K ε U) point₀)
      (nativeActualContractionGammaHom (nativeD5SixToActualCartan K))) :=
  nativeD5OriginalSixActualCompletedPointed_of_actualFlat K c i hi
    (nativeD5OriginalTransportedBundle K ε U) T₁ T₂ η₁ η₂ aff₁ aff₂ point₀ point₁ point₂ augmented

#print axioms nativeD5OriginalActualCompletedPointed_forChosenBundle
end HigherReconstruction.D5ActualAffine
end
