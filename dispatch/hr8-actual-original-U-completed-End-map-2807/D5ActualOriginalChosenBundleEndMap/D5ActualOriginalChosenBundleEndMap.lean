import D5ActualOriginalSixCompletedPointedActualFlat
import D5ActualBundleTransportEndEquiv

/-! Start the actual two-stage map at End(U) of the manuscript's
specified original bundle. The exact isomorphism of its old scheme
is an input, and the strict End ring equivalence is the actual
transport, not a separately chosen isomorphic algebra. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue HROriginalKMSixArcGlued HROriginalKMSixArcToOld
open HROriginalKMSixCompletedGlued HROriginalKMSixCompletedToArc
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)
variable {X : Scheme.{u}} (ε : literalSixChartScheme K ≅ X) (U : X.Modules)
variable (T₁ : (originalSixArcGlued K c).Modules) (T₂ : (originalSixCompletedGlued K c i hi).Modules)
variable (η₁ : NativeActualRelativeSectionUnit (originalSixArcToOld K c) ((nativeActualBundleTransportAlongIso ε).obj U) T₁)
variable (η₂ : NativeActualRelativeSectionUnit (originalSixCompletedToArc K c i hi) T₁ T₂)
variable (aff₁ : η₁.AffineLocalTensorInput) (aff₂ : η₂.AffineLocalTensorInput)
variable (point₀ : ∀ a, NativeActualTPointwiseSplit ((nativeActualBundleTransportAlongIso ε).obj U)
    (nativeD5OriginalSixOrderedAtlas K a))
variable (point₁ : ∀ a, NativeActualTPointwiseSplit T₁ (nativeD5ArcSixOrderedAtlas K c a))
variable (point₂ : ∀ a, NativeActualTPointwiseSplit T₂ (nativeD5CompletedSixOrderedAtlas K c i hi a))
variable (augmented : nativeActualOriginalAugmentedRow
    (nativeD5OriginalSixLocalizedFaces K ((nativeActualBundleTransportAlongIso ε).obj U) point₀)
    (nativeActualContractionGammaHom (nativeD5SixToActualCartan K)))

def nativeD5OriginalChosenBundleCompletedEndHom : End U →+* End T₂ :=
  (nativeD5OriginalSixActualCompletedPointed_of_actualFlat K c i hi
    ((nativeActualBundleTransportAlongIso ε).obj U) T₁ T₂ η₁ η₂ aff₁ aff₂ point₀ point₁ point₂
    augmented).choose.comp (nativeActualTransportEndEquiv ε U).toRingHom

theorem nativeD5OriginalChosenBundleCompletedEndHom_reads (x : End U) :
    nativeD5OriginalChosenBundleCompletedEndHom K c i hi ε U T₁ T₂ η₁ η₂
      aff₁ aff₂ point₀ point₁ point₂ augmented x =
    (nativeD5OriginalSixActualCompletedPointed_of_actualFlat K c i hi
      ((nativeActualBundleTransportAlongIso ε).obj U) T₁ T₂ η₁ η₂ aff₁ aff₂ point₀ point₁ point₂
      augmented).choose ((nativeActualBundleTransportAlongIso ε).map x) := rfl

#print axioms nativeD5OriginalChosenBundleCompletedEndHom
#print axioms nativeD5OriginalChosenBundleCompletedEndHom_reads
end HigherReconstruction.D5ActualAffine
end
