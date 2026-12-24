import HigherReconstruction.PaperJoins.Sec081ActualGlobalPureTensorEndEqualsSameCanonicalUnitPull
import D5ActualIndependentOldChosenBundleCompletedPointing
import D5ActualOriginalChosenBundleEndTwoTensorRead
import D5ActualOriginalSixWireReadsOneTmul

/-! The actual #2884 original pointed End map and the canonical
pullbacks along its own two actual chosen units agree on every
old endomorphism, even when the first arc is not flat. This is
not a conclusion from canonicality of two unrelated units. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry
open HigherReconstruction.D5Contact.Formal.Geometry.Affine
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMArcManuscriptCoordinates ChartLift Moment.Transfer.GeometryMap.Reduction
open HROriginalKMIndependentOldRawAtlas HROriginalSecondSixthGlue
open HROriginalKMSixArcGlued HROriginalKMSixArcToOld HROriginalKMSixArcContraction
open HROriginalKMSixCompletedGlued HROriginalKMSixCompletedToArc HROriginalKMSixCompletedContraction
open HROriginalFirstWire HROriginalKMOriginalCartanBase HROriginalKMArcGammaTarget
open HROriginalKMOriginalArcChartCompletedRings HROriginalKMActualOriginalCompletionFlat
open HigherReconstruction.D5Contact.Formal.GenericDoubleRoot HigherReconstruction.D5Contact.Formal.Singular
open scoped TensorProduct
universe u
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i^2 = -1)
variable (U : (independentOldRawScheme K).Modules)
variable (T₁ : (originalSixArcGlued K c).Modules)
variable (T₂ : (originalSixCompletedGlued K c i hi).Modules)
variable (η₁ : NativeActualRelativeSectionUnit (originalSixArcToOld K c) (nativeD5IndependentOldTransportedBundle K U) T₁)
variable (η₂ : NativeActualRelativeSectionUnit (originalSixCompletedToArc K c i hi) T₁ T₂)
variable (aff₁ : η₁.AffineLocalTensorInput) (aff₂ : η₂.AffineLocalTensorInput)
variable (point₀ : ∀ a, NativeActualTPointwiseSplit (nativeD5IndependentOldTransportedBundle K U) (nativeD5OriginalSixOrderedAtlas K a))
variable (point₁ : ∀ a, NativeActualTPointwiseSplit T₁ (nativeD5ArcSixOrderedAtlas K c a))
variable (point₂ : ∀ a, NativeActualTPointwiseSplit T₂ (nativeD5CompletedSixOrderedAtlas K c i hi a))
variable (augmented : nativeActualOriginalAugmentedRow
  (nativeD5OriginalSixLocalizedFaces K (nativeD5IndependentOldTransportedBundle K U) point₀)
  (nativeActualContractionGammaHom (nativeD5SixToActualCartan K)))

theorem nativeD5ActualOriginalTwoTensorEndIsItsOwnCanonicalPull81
    (hc₁ : η₁.IsCanonicalPullbackUnit) (hc₂ : η₂.IsCanonicalPullbackUnit) (x : End U) :
    nativeD5IndependentOldChosenBundleCompletedEndHom K c i hi U T₁ T₂ η₁ η₂ aff₁ aff₂ point₁ point₂ point₀ augmented x =
      η₂.originalCanonicalEndRingHom81 hc₂
        (η₁.originalCanonicalEndRingHom81 hc₁ ((nativeActualBundleTransportAlongIso (nativeToIndependentOldRawIso K)).map x)) := by
  let oldIso := nativeToIndependentOldRawIso K
  let T₀ := nativeD5IndependentOldTransportedBundle K U
  letI := originalWireArcDiskAlgebra c
  letI := completedOriginalTargetAlgebra c
  letI : Algebra (OriginalParameters K) (End T₀) := nativeActualGlobalEndBaseAlgebra
    (nativeActualContractionGammaHom (nativeD5SixToActualCartan K)) T₀
  letI : Algebra (Surface c) (End T₁) := nativeActualGlobalEndBaseAlgebra
    (nativeActualContractionGammaHom (originalSixArcContraction K c i hi)) T₁
  let H := nativeD5OriginalSixTwoStageGlobalHZero K c i hi T₀ T₁ T₂ η₁ η₂ aff₁ aff₂ point₀ point₁ point₂ augmented
    (actualOriginalSurfaceCompletionFlat c)
  let z := (nativeActualBundleTransportAlongIso oldIso).map x
  have raw := nativeD5OriginalChosenBundleCompletedEnd_reads_two_tensors K c i hi oldIso U T₁ T₂ η₁ η₂ aff₁ aff₂
    point₀ point₁ point₂ augmented x
  have firstScalar := nativeD5FirstArcHZeroOverWireReads_one_tmul K c i hi point₁ H.1 z
  have raw' :
    nativeD5IndependentOldChosenBundleCompletedEndHom K c i hi U T₁ T₂ η₁ η₂ aff₁ aff₂ point₁ point₂ point₀ augmented x =
      H.2.ringIso ((1:Local.BaseRing c)⊗ₜ[Surface c]H.1.ringIso ((1:Base K)⊗ₜ[OriginalParameters K]z)) :=
    raw.trans (congrArg (fun y : End T₁ => H.2.ringIso ((1:Local.BaseRing c)⊗ₜ[Surface c]y)) firstScalar)
  let h₁ := nativeD5FirstSixAffineUnit_fromAffineLocalTensor K c T₀ T₁ η₁ aff₁
  let h₂ := nativeD5CompletedSixAffineUnit_fromAffineLocalTensor K c i hi T₁ T₂ η₂ aff₂
  have same₁ := funext (nativeD5ArcSixOrderedAtlas_inverse K c)
  let Q₁ := Eq.mp (congrArg (fun V => NativeActualCechLocalizedFaces V T₁) same₁)
    (nativeD5ArcSixLocalizedFaces K c T₁ point₁)
  let overlap₁ := Eq.mp (congrArg (fun V => ∀ s t : Intersection 6 0, NativeOriginalAtlasOverlapData T₁
    (nativeActualCechZeroOpen V s) (nativeActualCechZeroOpen V t)) same₁)
    (nativeD5ArcSixCechZeroOverlap K c T₁ point₁)
  have canon₁ := NativeActualGlobalHZeroWithRead.actualGlobalOriginalPureTensorEqualsCanonicalLift81
    η₁ h₁ (nativeD5FirstArcSixFiniteOuterRingSquare K c i hi)
    H.1 Q₁ (nativeD5OriginalSixOrderedAtlas_cover K) overlap₁ hc₁ z
  have same₂ := funext (nativeD5CompletedSixOrderedAtlas_inverse K c i hi)
  let Q₂ := Eq.mp (congrArg (fun V => NativeActualCechLocalizedFaces V T₂) same₂)
    (nativeD5CompletedSixLocalizedFaces K c i hi T₂ point₂)
  let overlap₂ := Eq.mp (congrArg (fun V => ∀ s t : Intersection 6 0, NativeOriginalAtlasOverlapData T₂
    (nativeActualCechZeroOpen V s) (nativeActualCechZeroOpen V t)) same₂)
    (nativeD5CompletedSixCechZeroOverlap K c i hi T₂ point₂)
  have cover₁ : (⨆ a,nativeD5ArcSixOrderedAtlas K c a)=⊤ := by
    rw [same₁]
    exact nativeActualInverseAtlas_cover (originalSixArcToOld K c) (nativeD5OriginalSixOrderedAtlas K) (nativeD5OriginalSixOrderedAtlas_cover K)
  have canon₂ := NativeActualGlobalHZeroWithRead.actualGlobalOriginalPureTensorEqualsCanonicalLift81
    η₂ h₂ (nativeD5CompletedSixFiniteOuterRingSquare K c i hi)
    H.2 Q₂ cover₁ overlap₂ hc₂ (η₁.originalCanonicalEndRingHom81 hc₁ z)
  exact raw'.trans ((congrArg (fun y : End T₁ => H.2.ringIso ((1:Local.BaseRing c)⊗ₜ[Surface c]y)) canon₁).trans canon₂)

#print axioms nativeD5ActualOriginalTwoTensorEndIsItsOwnCanonicalPull81
end HigherReconstruction.D5ActualAffine
end
