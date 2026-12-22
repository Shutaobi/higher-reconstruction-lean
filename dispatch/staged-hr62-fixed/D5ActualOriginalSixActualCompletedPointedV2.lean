import D5ActualOriginalSixTwoStageActualGlobalHZero
import D5ActualOriginalFirstSixGlobalEndWireReads
import D5ActualOriginalCompletedEndPointed
import HROriginalKMSixArcWireCartesian

/-! Apply the original marked completion theorem to both global
End comparisons of the same selected bundle on the actual old,
arc, and completed six-covers. The root supplied tilting/affine
sheaf hypotheses remain explicit; the output is the concrete
marked original End map and its reduction, not arbitrary End
isomorphisms named by a hypothesis. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Affine
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue HROriginalFirstWire HROriginalKMSixArcGlued HROriginalKMSixArcToOld
open HROriginalKMSixArcContraction HROriginalKMSixArcWireCartesian
open HROriginalKMSixCompletedGlued HROriginalKMSixCompletedToArc HROriginalKMSixCompletedContraction
open HROriginalKMOriginalArcChartCompletedRings HROriginalKMArcManuscriptCoordinates
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

set_option maxHeartbeats 400000 in
def nativeD5OriginalSixActualCompletedPointed
    (T₀ : (literalSixChartScheme K).Modules) (T₁ : (originalSixArcGlued K c).Modules)
    (T₂ : (originalSixCompletedGlued K c i hi).Modules)
    (η₁ : NativeActualRelativeSectionUnit (originalSixArcToOld K c) T₀ T₁)
    (η₂ : NativeActualRelativeSectionUnit (originalSixCompletedToArc K c i hi) T₁ T₂)
    (aff₁ : η₁.AffineLocalTensorInput) (aff₂ : η₂.AffineLocalTensorInput)
    (point₀ : ∀ a, NativeActualTPointwiseSplit T₀ (nativeD5OriginalSixOrderedAtlas K a))
    (point₁ : ∀ a, NativeActualTPointwiseSplit T₁ (nativeD5ArcSixOrderedAtlas K c a))
    (point₂ : ∀ a, NativeActualTPointwiseSplit T₂ (nativeD5CompletedSixOrderedAtlas K c i hi a))
    (augmented : nativeActualOriginalAugmentedRow (nativeD5OriginalSixLocalizedFaces K T₀ point₀)
      (nativeActualContractionGammaHom (nativeD5SixToActualCartan K)))
    (flat : NativeActualFlatAlong (completedOriginalTargetAlgebra c)) :=
  letI := originalWireArcDiskAlgebra c
  letI := completedOriginalTargetAlgebra c
  let H := nativeD5OriginalSixTwoStageGlobalHZero K c i hi T₀ T₁ T₂ η₁ η₂
    aff₁ aff₂ point₀ point₁ point₂ augmented flat
  let F₁ := nativeD5FirstArcHZeroOverWireReads K c i hi point₁ H.1
  actualOriginalCompletedEndPointed_exists c i hi
    (literalSixChartToFirst K ≫ toOriginalHypersurface K) (originalSixArcContraction K c i hi)
    (originalSixArcToOld K c) (originalSixArc_global_cartesian_over_wire K c i hi).w
    T₀ T₁ F₁.ringIso F₁.reads
    (originalSixCompletedContraction K c i hi) T₂ H.2.ringIso

#print axioms nativeD5OriginalSixActualCompletedPointed
end HigherReconstruction.D5ActualAffine
end
