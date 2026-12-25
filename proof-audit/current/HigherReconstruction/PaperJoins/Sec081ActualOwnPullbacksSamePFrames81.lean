import HigherReconstruction.PaperJoins.Sec081ActualNamedPullbacksAtOwnU81
import HigherReconstruction.PaperJoins.Sec081NativeOwnUCentralGDInputsForCor85

/-! Same A-only geometric composition and actual local frames, before any
G-type, tilting derived realization, or proper duality output. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing
open HigherReconstruction.D5Contact.Formal.Geometry
open HigherReconstruction.D5Contact.Formal.Geometry.Affine ChartLift
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMArcManuscriptCoordinates
open HigherReconstruction.D5Contact.Formal.Geometry.Cech Time
open HROriginalKMOriginalCartanBase
open HROriginalKMIndependentOldRawAtlas HROriginalSecondSixthGlue
open HROriginalKMSixArcGlued HROriginalKMSixArcToOld HROriginalKMSixCompletedToArc
open HROriginalPublishedIndependentArc HROriginalPublishedIndependentCompleted HROriginalPublishedCentralCut
open Moment Moment.Transfer Extending Moment.Transfer.GeometryMap Moment.Transfer.GeometryMap.Reduction Summands
open FiniteQuotient FiniteQuotient.Standard FiniteQuotient.Recognition.Periodic
open Fibre.McKay HigherReconstruction.D5Contact.Formal.Geometry.Fibre
open HigherReconstruction.D5Contact.Formal.Geometry.Generation
open HigherReconstruction.D5Contact.Formal.Geometry.Fibre.FibreLift
open HigherReconstruction.HHPrimitive HigherReconstruction.HHPrimitive.COS
open HROriginalKMMarkedP1 Chart HROriginalKMCompletedNoetherianInput
open HROriginalKMSixCompletedContraction HROriginalKMCompletedNoetherianInput
open HROriginalPublishedIndependentCompleted
open scoped TensorProduct
universe u v₀ w₀
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 350000
variable {K : Type u} [Field K] [CharZero K]
variable (c i : K) (hi : i^2 = -1)
variable {U : (independentOldRawScheme K).Modules}
variable {U₀ : (independentOldZeroCartanScheme K).Modules}
variable (η₀ : NativeActualRelativeSectionUnit (independentOldZeroCartanToOld K) U U₀)


namespace NativeOwnUPullbacksForCor85
variable {c i hi η₀}
variable (A : NativeOwnUPullbacksForCor85 c i hi η₀)

def ownEtaT :=
  nativeD5PublishedOldToCompletedUnitOfItsOwnTwoTensors81 K c i hi U
    A.T₁ A.T A.η₁ A.η₂

def ownP : NativeD5WholeCentralSameOriginalUnits K c i hi
    (U:=U) (U₀:=U₀) (T:=A.T) (V₀:=A.V₀) (Vt:=A.Vt) :=
  nativeD5WholeCentralUnitsOfNamedAffinePullbacks K c i hi
    A.Awin η₀ A.η'₀
    (nativeD5PublishedOldToCompletedUnitOfItsOwnTwoTensors81 K c i hi U A.T₁ A.T A.η₁ A.η₂)
    A.η't A.aw₀ A.aw'₀ A.awt A.aw't

theorem ownHC : (ownP (A:=A)).oldToCompleted.IsCanonicalPullbackUnit :=
  nativeD5PublishedOldToCompletedUnitOfItsOwnTwoTensors_isCanonical81
    K c i hi U A.T₁ A.T A.η₁ A.η₂
    (nativeActualBundleTransportIsoUnit_isCanonical81 (nativeToIndependentOldRawIso K) U)
    A.hc₁ A.hc₂
    (nativeActualModuleDirectImageSectionUnit_iso_isCanonical81
      (nativeToPublishedIndependentCompleted K c i hi) A.T)

theorem ownFrames :
    (∀ a,NativeActualTPointwiseSplit (nativeD5IndependentOldTransportedBundle K U)
      (nativeD5OriginalSixOrderedAtlas K a)) ∧
    (∀ a,NativeActualTPointwiseSplit A.T₁ (nativeD5ArcSixOrderedAtlas K c a)) ∧
    (∀ a,NativeActualTPointwiseSplit (nativeD5PublishedBundleAsNative K c i hi A.T)
      (nativeD5CompletedSixOrderedAtlas K c i hi a)) ∧
    (∀ a,NativeActualTPointwiseSplit A.V₀ (nativeD5PublishedCentralOrderedAtlas K c i hi a)) ∧
    (∀ a,NativeActualTPointwiseSplit A.Vt (nativeD5PublishedCentralOrderedAtlas K c i hi a)) ∧
    (∀ a,NativeActualTPointwiseSplit A.T (nativeD5PublishedCompletedOrderedAtlas K c i hi a)) := by
  let ηt := nativeD5PublishedOldToCompletedUnitOfItsOwnTwoTensors81 K c i hi U A.T₁ A.T A.η₁ A.η₂
  let P : NativeD5WholeCentralSameOriginalUnits K c i hi
      (U:=U) (U₀:=U₀) (T:=A.T) (V₀:=A.V₀) (Vt:=A.Vt) :=
    nativeD5WholeCentralUnitsOfNamedAffinePullbacks K c i hi
      A.Awin η₀ A.η'₀ ηt A.η't A.aw₀ A.aw'₀ A.awt A.aw't
  have hc : P.oldToCompleted.IsCanonicalPullbackUnit :=
    nativeD5PublishedOldToCompletedUnitOfItsOwnTwoTensors_isCanonical81
      K c i hi U A.T₁ A.T A.η₁ A.η₂
      (nativeActualBundleTransportIsoUnit_isCanonical81 (nativeToIndependentOldRawIso K) U)
      A.hc₁ A.hc₂
      (nativeActualModuleDirectImageSectionUnit_iso_isCanonical81
        (nativeToPublishedIndependentCompleted K c i hi) A.T)
  have ht : P.completedToCentral.IsCanonicalPullbackUnit := A.hcTime
  have hZero : P.oldZero.IsCanonicalPullbackUnit := A.hcZero
  have hZeroTo : P.zeroToCentral.IsCanonicalPullbackUnit := A.hcZeroTo
  exact nativeD5OriginalChosenAllAtlasPointwiseFrames81 (P:=P)
    A.Aframes A.old A.η₁ A.hc₁ hc ht hZero hZeroTo



/-- The original old tilting Ext calculation produces the augmented
row of the completed native six charts for every actual completed
frame choice. In particular no flatness of the Cartan arc is assumed. -/
theorem ownNativeCompletedAugmentedFromOldTilt81
    {DOld : Type v₀} [Category.{w₀} DOld]
    (embedOld : (literalSixChartScheme K).Modules ⥤ DOld)
    (shiftsOld : ℤ → DOld ⥤ DOld)
    (tiltsOld : Tilts shiftsOld (embedOld.obj (nativeD5IndependentOldTransportedBundle K U)))
    (extOld : ∀ point : ∀ a,NativeActualTPointwiseSplit (nativeD5IndependentOldTransportedBundle K U)
        (nativeD5OriginalSixOrderedAtlas K a),
      let P₀ := nativeD5OriginalSixLocalizedFaces K (nativeD5IndependentOldTransportedBundle K U) point
      let O₀ := nativeD5OriginalSixOrderedAtlas K
      let a₀ := nativeActualContractionGammaHom (nativeD5SixToActualCartan K)
      letI : ∀ s,Algebra (OriginalParameters K)
          (NativeActualCechEndSlot O₀ (nativeD5IndependentOldTransportedBundle K U) s) := fun s =>
        nativeActualEndOnOpenBaseAlgebra a₀ (nativeAtlasFiniteIntersection O₀ s) (nativeD5IndependentOldTransportedBundle K U)
      let r₀ := (P₀.nonemptyRestrictions a₀).asStrict.edges
      ∀ n : ℕ, (embedOld.obj (nativeD5IndependentOldTransportedBundle K U) ⟶
        (shiftsOld ((n:ℤ)+1)).obj (embedOld.obj (nativeD5IndependentOldTransportedBundle K U))) ≃
        positive (delta r₀ 0) (fun k => delta r₀ (k+1)) n)
    (point : ∀ s, NativeActualTPointwiseSplit (nativeD5PublishedBundleAsNative K c i hi A.T)
      ((nativeD5CompletedSixOrderedAtlas K c i hi) s)) :
    nativeActualOriginalAugmentedRow (nativeD5CompletedSixLocalizedFaces K c i hi
      (nativeD5PublishedBundleAsNative K c i hi A.T) point)
      (nativeActualContractionGammaHom (originalSixCompletedContraction K c i hi)) := by
  have frames := ownFrames (A:=A)
  have augmented := nativeD5OriginalSixAugmented_fromSameTilting K
    (nativeD5IndependentOldTransportedBundle K U) frames.1 embedOld tiltsOld (extOld frames.1)
  exact nativeD5OriginalSixTwoStageFullAugmented81 K c i hi
    (nativeD5IndependentOldTransportedBundle K U) A.T₁
    (nativeD5PublishedBundleAsNative K c i hi A.T)
    A.η₁ A.η₂ A.aff₁ A.aff₂ frames.1 frames.2.1 point augmented

#print axioms ownNativeCompletedAugmentedFromOldTilt81

#print axioms ownHC
#print axioms ownFrames
end NativeOwnUPullbacksForCor85
end HigherReconstruction.D5ActualAffine
end
