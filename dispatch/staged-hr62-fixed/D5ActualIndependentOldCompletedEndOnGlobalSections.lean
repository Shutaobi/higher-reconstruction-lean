import D5ActualIndependentOldChosenBundleCompletedPointing
import D5ActualIndependentOldChosenBundlePullbackUnits
import D5ActualOriginalChosenBundleEndTwoTensorRead
import D5ActualOriginalSixWireReadsOneTmul
import D5ActualGlobalHZeroActsOnGlobalUnit
import D5ActualBundleTransportIsoUnitEndAction

/-! The independently glued old U's global sections see the same
literal End map as the completed pointed comparison.  We compose
the actual scheme-isomorphism unit and the two true section units.
Both Cech comparisons act on those very sections, and the first
wire/disk scalar renaming preserves the pure original End tensor. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMArcManuscriptCoordinates
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5ActualAffine
open GenericDoubleRoot Weyl Singular ChartLift Cech
open KMOverlap.UniversalSixth
open KMOverlap.UniversalSixth.HROriginalKMOriginalCartanBase
open HROriginalKMIndependentOldRawAtlas HROriginalSecondSixthGlue
open HROriginalKMSixArcGlued HROriginalKMSixArcToOld HROriginalKMSixArcContraction
open HROriginalKMSixCompletedGlued HROriginalKMSixCompletedToArc
open HROriginalKMOriginalArcChartCompletedRings HROriginalKMActualOriginalCompletionFlat
open scoped TensorProduct
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)
variable (U : (independentOldRawScheme K).Modules)
variable (T₁ : (originalSixArcGlued K c).Modules) (T₂ : (originalSixCompletedGlued K c i hi).Modules)
variable (η₁ : NativeActualRelativeSectionUnit (originalSixArcToOld K c) (nativeD5IndependentOldTransportedBundle K U) T₁)
variable (η₂ : NativeActualRelativeSectionUnit (originalSixCompletedToArc K c i hi) T₁ T₂)
variable (aff₁ : η₁.AffineLocalTensorInput) (aff₂ : η₂.AffineLocalTensorInput)
variable (point₀ : ∀ a, NativeActualTPointwiseSplit (nativeD5IndependentOldTransportedBundle K U)
    (nativeD5OriginalSixOrderedAtlas K a))
variable (point₁ : ∀ a, NativeActualTPointwiseSplit T₁ (nativeD5ArcSixOrderedAtlas K c a))
variable (point₂ : ∀ a, NativeActualTPointwiseSplit T₂ (nativeD5CompletedSixOrderedAtlas K c i hi a))
variable (augmented : nativeActualOriginalAugmentedRow
    (nativeD5OriginalSixLocalizedFaces K (nativeD5IndependentOldTransportedBundle K U) point₀)
    (nativeActualContractionGammaHom (nativeD5SixToActualCartan K)))

set_option maxHeartbeats 550000 in
theorem nativeD5IndependentOldCompletedEnd_acts_on_original_globalSections
    (f : End U) (x : chartSections (⊤ : (independentOldRawScheme K).Opens) U) :
    let η := nativeD5IndependentOldCompletedSectionUnit K c U T₁ η₁ i hi T₂ η₂
    let a := nativeD5IndependentOldChosenBundleCompletedEndHom K c i hi U T₁ T₂ η₁ η₂ aff₁ aff₂
      (point₀ := point₀) (point₁ := point₁) (point₂ := point₂) augmented
    evalLinear (⊤ : (originalSixCompletedGlued K c i hi).Opens) T₂ (a f)
      (η.nat.app (op (⊤ : (independentOldRawScheme K).Opens)) x) =
    η.nat.app (op (⊤ : (independentOldRawScheme K).Opens)) (evalLinear ⊤ U f x) := by
  let ε := nativeToIndependentOldRawIso K
  let F := nativeActualBundleTransportAlongIso ε
  let T₀ := nativeD5IndependentOldTransportedBundle K U
  let η₀ := nativeActualBundleTransportIsoUnit ε U
  letI := originalWireArcDiskAlgebra c
  letI := completedOriginalTargetAlgebra c
  letI : Algebra (OriginalParameters K) (End T₀) :=
    nativeActualGlobalEndBaseAlgebra (nativeActualContractionGammaHom (nativeD5SixToActualCartan K)) T₀
  letI : Algebra (Surface c) (End T₁) := nativeActualGlobalEndBaseAlgebra
    (nativeActualContractionGammaHom (originalSixArcContraction K c i hi)) T₁
  let H := nativeD5OriginalSixTwoStageGlobalHZero K c i hi T₀ T₁ T₂ η₁ η₂
    aff₁ aff₂ point₀ point₁ point₂ augmented (actualOriginalSurfaceCompletionFlat c)
  let f₀ : End T₀ := F.map f
  let f₁ : End T₁ := H.1.ringIso ((1 : Base K) ⊗ₜ[OriginalParameters K] f₀)
  let Ψ (z : End T₁) : End T₂ := H.2.ringIso ((1 : Local.BaseRing c) ⊗ₜ[Surface c] z)
  let a := nativeD5IndependentOldChosenBundleCompletedEndHom K c i hi U T₁ T₂ η₁ η₂ aff₁ aff₂
    (point₀ := point₀) (point₁ := point₁) (point₂ := point₂) augmented
  have readTwo := nativeD5OriginalChosenBundleCompletedEnd_reads_two_tensors K c i hi ε U T₁ T₂ η₁ η₂
    aff₁ aff₂ point₀ point₁ point₂ augmented f
  have readFirst := nativeD5FirstArcHZeroOverWireReads_one_tmul K c i hi point₁ H.1 f₀
  have same : a f = Ψ f₁ := readTwo.trans (congrArg Ψ readFirst)
  let x₀ : chartSections (⊤ : (literalSixChartScheme K).Opens) T₀ :=
    η₀.nat.app (op (⊤ : (independentOldRawScheme K).Opens)) x
  let x₁ : chartSections (⊤ : (originalSixArcGlued K c).Opens) T₁ :=
    η₁.nat.app (op (⊤ : (literalSixChartScheme K).Opens)) x₀
  have h₀ := nativeActualBundleTransportIsoUnit_reads_end ε U ⊤ f x
  have h₁ := H.1.ringIso_one_tmul_acts_on_actual_global_unit (nativeD5OriginalSixOrderedAtlas_cover K) f₀ x₀
  have h₂ := H.2.ringIso_one_tmul_acts_on_actual_global_unit (nativeD5ArcSixOrderedAtlas_cover K c) f₁ x₁
  change evalLinear ⊤ T₂ (a f) (η₂.nat.app (op (⊤ : (originalSixArcGlued K c).Opens)) x₁) =
    η₂.nat.app (op (⊤ : (originalSixArcGlued K c).Opens))
      (η₁.nat.app (op (⊤ : (literalSixChartScheme K).Opens))
        (η₀.nat.app (op (⊤ : (independentOldRawScheme K).Opens)) (evalLinear ⊤ U f x)))
  rw [same]
  exact h₂.trans ((congrArg (fun y : chartSections (⊤ : (originalSixArcGlued K c).Opens) T₁ =>
    η₂.nat.app (op (⊤ : (originalSixArcGlued K c).Opens)) y)
    (h₁.trans (congrArg (fun y : chartSections (⊤ : (literalSixChartScheme K).Opens) T₀ =>
      η₁.nat.app (op (⊤ : (literalSixChartScheme K).Opens)) y) h₀))))

#print axioms nativeD5IndependentOldCompletedEnd_acts_on_original_globalSections
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMArcManuscriptCoordinates
end
