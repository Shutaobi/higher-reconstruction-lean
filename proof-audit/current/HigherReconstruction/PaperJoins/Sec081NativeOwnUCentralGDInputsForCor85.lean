import HigherReconstruction.PaperJoins.Sec081ActualPaperPhysicalCor85WitnessFromOwnUAndActualCentralGD

/-! The exact original named geometric inputs, factored once per
parameter. Both sides share the actual chosen U, U₀, η₀ and Kar.
The physical witness is produced by the already checked actual
own-U central-GD theorem, never supplied as an independent premise. -/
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
universe u v w v₀ w₀
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 350000
attribute [local instance] centralAlg local_ring HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.noeth Disk.Ordered.scalars Fibre.MF.scalars central_local
attribute [local instance] Disk.tower Transfer.disk_finite Disk.fibre
attribute [local instance] HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Fibre.residue
variable {K : Type u} [Field K] [CharZero K]
variable [IsLocalRing (centralRing K)]
variable (c i : K) (hi : i^2 = -1)
variable {U : (independentOldRawScheme K).Modules}
variable {U₀ : (independentOldZeroCartanScheme K).Modules}
variable (η₀ : NativeActualRelativeSectionUnit (independentOldZeroCartanToOld K) U U₀)

structure NativeOwnUCentralGDInputsForCor85 where
  T₁ : (originalSixArcGlued K c).Modules
  T : (publishedIndependentCompleted K c i hi).Modules
  V₀ : (publishedCompletedCentralSurface K c i hi).Modules
  Vt : (publishedCompletedCentralSurface K c i hi).Modules
  η₁ : NativeActualRelativeSectionUnit (originalSixArcToOld K c) (nativeD5IndependentOldTransportedBundle K U) T₁
  η₂ : NativeActualRelativeSectionUnit (originalSixCompletedToArc K c i hi) T₁ (nativeD5PublishedBundleAsNative K c i hi T)
  aff₁ : η₁.AffineLocalTensorInput
  aff₂ : η₂.AffineLocalTensorInput
  Awin : NativeActualStacks01SDAffineBaseChange.{u}
  η'₀ : NativeActualRelativeSectionUnit (publishedWholeCentralToOldZero K c i hi) U₀ V₀
  η't : NativeActualRelativeSectionUnit (publishedCompletedCentralSurface_toGraph K c i hi) T Vt
  aw₀ : NativeActualStacks01I9ForChosenUnit η₀
  aw'₀ : NativeActualStacks01I9ForChosenUnit η'₀
  awt : NativeActualStacks01I9ForChosenUnit
    (nativeD5PublishedOldToCompletedUnitOfItsOwnTwoTensors81 K c i hi U T₁ T η₁ η₂)
  aw't : NativeActualStacks01I9ForChosenUnit η't
  hc₁ : η₁.IsCanonicalPullbackUnit
  hc₂ : η₂.IsCanonicalPullbackUnit
  hcZero : η₀.IsCanonicalPullbackUnit
  hcZeroTo : η'₀.IsCanonicalPullbackUnit
  hcTime : η't.IsCanonicalPullbackUnit
  Aframes : NativeActualStacks03DOPullbackFrames81.{u}
  old : NativeActualTPointwiseSplit U (⊤ : (independentOldRawScheme K).Opens)
  DOld : Type v₀
  [oldCat : Category.{w₀} DOld]
  embedOld : (literalSixChartScheme K).Modules ⥤ DOld
  shiftsOld : ℤ → DOld ⥤ DOld
  tiltsOld : Tilts shiftsOld (embedOld.obj (nativeD5IndependentOldTransportedBundle K U))
  extOld : ∀ point : ∀ a,NativeActualTPointwiseSplit (nativeD5IndependentOldTransportedBundle K U)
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
      positive (delta r₀ 0) (fun k => delta r₀ (k+1)) n
  tag0316 : AdicCompletionNoetherian0316.{u}
  finiteEnd : letI := nativeActualGlobalEndBaseAlgebra (nativeActualContractionGammaHom (originalSixCompletedContraction K c i hi)) (nativeD5PublishedBundleAsNative K c i hi T)
    Module.Finite (Local.BaseRing c) (End (nativeD5PublishedBundleAsNative K c i hi T))
  traceZero : ∀ point : ∀ s,NativeActualTPointwiseSplit (nativeD5PublishedBundleAsNative K c i hi T) ((nativeD5CompletedSixOrderedAtlas K c i hi) s),
    letI := nativeActualGlobalEndBaseAlgebra (nativeActualContractionGammaHom (originalSixCompletedContraction K c i hi)) (nativeD5PublishedBundleAsNative K c i hi T)
    letI : ∀ s,Module (Local.BaseRing c) (NativeActualCechCovectorSlot (nativeD5CompletedSixOrderedAtlas K c i hi) (nativeD5PublishedBundleAsNative K c i hi T) s) :=
      fun s => nativeActualCechCovectorBaseModule (nativeActualContractionGammaHom (originalSixCompletedContraction K c i hi)) (nativeD5CompletedSixOrderedAtlas K c i hi) (nativeD5PublishedBundleAsNative K c i hi T) s
    Nonempty (Module.Dual (Local.BaseRing c) (End (nativeD5PublishedBundleAsNative K c i hi T)) ≃ₗ[(Local.BaseRing c)]
      ↥(nativeD5CompletedActualTraceZeroCycles K c i hi (nativeD5PublishedBundleAsNative K c i hi T) point))
  posGD : ∀ point : ∀ s,NativeActualTPointwiseSplit (nativeD5PublishedBundleAsNative K c i hi T) ((nativeD5CompletedSixOrderedAtlas K c i hi) s),
    letI : IsNoetherianRing (Local.BaseRing c) := actualD5CompletedTarget_noetherian_of_tag0316 c tag0316
    (nativeD5CompletedSixLocalizedFaces K c i hi (nativeD5PublishedBundleAsNative K c i hi T) point).NativeActualPositiveGrothendieckDualityInput81 (nativeActualContractionGammaHom (originalSixCompletedContraction K c i hi)) finiteEnd
  scalarCentral : Function.Bijective (nativeD5PublishedCentralGamma K c i hi)
  centralZeroGD : ∀ point : ∀ a,NativeActualTPointwiseSplit V₀
      (nativeD5PublishedCentralOrderedAtlas K c i hi a),
    nativeActualOriginalAugmentedRow (nativeD5PublishedCentralCechFaces K c i hi V₀ point)
      (nativeD5PublishedCentralGamma K c i hi) →
    NativeD5PublishedCentralTraceZeroGD81 K c i hi V₀ point
  finite0 : letI := nativeActualGlobalEndBaseAlgebra (nativeD5PublishedCentralGamma K c i hi) V₀; Module.Finite (centralRing K) (End V₀)
  Der : Type v
  [derCat : Category.{w} Der]
  [derPreadditive : Preadditive Der]
  embed : (publishedCompletedCentralSurface K c i hi).Modules⥤Der
  [embedAdd : Functor.Additive embed]
  [embedReflects : embed.ReflectsIsomorphisms]
  shifts : ℤ→Der⥤Der
  closedPB : NativeClosedScalarPullback81.{u}
  descent : NativePoneCompatibleRankOneDescent81 K
  r : Fin 4
  DQ₀ : Type v
  DQ₁ : Type v
  DQ₂ : Type v
  [q₀Cat : Category.{w} DQ₀]
  [q₁Cat : Category.{w} DQ₁]
  [q₂Cat : Category.{w} DQ₂]
  [q₁Zero : HasZeroMorphisms DQ₁]
  [q₂Zero : HasZeroMorphisms DQ₂]
  FQ₀ : NativeActualQCModules (independentOldRawScheme K) ⥤ DQ₀
  FQ₁ : NativeActualQCModules (independentOldZeroCartanScheme K) ⥤ DQ₁
  FQ₂ : NativeActualQCModules (publishedCompletedCentralSurface K c i hi) ⥤ DQ₂
  SQ₀ : ℤ→DQ₀⥤DQ₀
  SQ₁ : ℤ→DQ₁⥤DQ₁
  SQ₂ : ℤ→DQ₂⥤DQ₂
  oldLink : NativeActualQCAdjacentDerivedData81 (independentOldZeroCartanToOld K)
    FQ₀ FQ₁ SQ₀ SQ₁
    ⟨U,nativeActualAffineQC_of_pointwiseSplit old⟩
    ⟨U₀,nativeActualAffineQC_of_pointwiseSplit
      (nativeActualPointwiseFrames_of_canonicalPullback81 Aframes η₀ hcZero old)⟩ η₀
  centralLink : ∀ f₀ : ∀ a,NativeActualTPointwiseSplit V₀
      (nativeD5PublishedCentralOrderedAtlas K c i hi a),
    NativeActualQCAdjacentDerivedData81 (publishedWholeCentralToOldZero K c i hi)
      FQ₁ FQ₂ SQ₁ SQ₂
      ⟨U₀,nativeActualAffineQC_of_pointwiseSplit
        (nativeActualPointwiseFrames_of_canonicalPullback81 Aframes η₀ hcZero old)⟩
      (originalCentralActualBundleQC81 c i hi V₀ f₀) η'₀
  origin : Detects SQ₀ (FQ₀.obj ⟨U,nativeActualAffineQC_of_pointwiseSplit old⟩)
  incl : DQ₂⥤Der
  [inclFaithful : incl.Faithful]
  [inclZeros : incl.PreservesZeroMorphisms]
  degreeRead : FQ₂ ⋙ incl ≅ (nativeActualAffineQC (publishedCompletedCentralSurface K c i hi)).ι ⋙ embed
  shiftRead : ∀ n, SQ₂ n ⋙ incl ≅ incl ⋙ shifts n
  qcPush : NativeClosedDirectImageAffineQC81.{u}
  comparison : NativeCentralExceptionalPoneAffineCechComparison81 c i hi r embed shifts
  Sref : Moment.V→Type u
  [addSref : ∀ j, AddCommGroup (Sref j)]
  [modSref : ∀ j, Module (centralRing K) (Sref j)]
  std : Classification (centralRing K) Sref

namespace NativeOwnUCentralGDInputsForCor85
variable {c i hi η₀}
variable (G : NativeOwnUCentralGDInputsForCor85 c i hi η₀)

def ownEtaT :=
  nativeD5PublishedOldToCompletedUnitOfItsOwnTwoTensors81 K c i hi U
    G.T₁ G.T G.η₁ G.η₂

def ownP : NativeD5WholeCentralSameOriginalUnits K c i hi
    (U:=U) (U₀:=U₀) (T:=G.T) (V₀:=G.V₀) (Vt:=G.Vt) :=
  nativeD5WholeCentralUnitsOfNamedAffinePullbacks K c i hi
    G.Awin η₀ G.η'₀
    (nativeD5PublishedOldToCompletedUnitOfItsOwnTwoTensors81 K c i hi U G.T₁ G.T G.η₁ G.η₂)
    G.η't G.aw₀ G.aw'₀ G.awt G.aw't

theorem ownHC : (ownP (G:=G)).oldToCompleted.IsCanonicalPullbackUnit :=
  nativeD5PublishedOldToCompletedUnitOfItsOwnTwoTensors_isCanonical81
    K c i hi U G.T₁ G.T G.η₁ G.η₂
    (nativeActualBundleTransportIsoUnit_isCanonical81 (nativeToIndependentOldRawIso K) U)
    G.hc₁ G.hc₂
    (nativeActualModuleDirectImageSectionUnit_iso_isCanonical81
      (nativeToPublishedIndependentCompleted K c i hi) G.T)

theorem ownFrames :
    (∀ a,NativeActualTPointwiseSplit (nativeD5IndependentOldTransportedBundle K U)
      (nativeD5OriginalSixOrderedAtlas K a)) ∧
    (∀ a,NativeActualTPointwiseSplit G.T₁ (nativeD5ArcSixOrderedAtlas K c a)) ∧
    (∀ a,NativeActualTPointwiseSplit (nativeD5PublishedBundleAsNative K c i hi G.T)
      (nativeD5CompletedSixOrderedAtlas K c i hi a)) ∧
    (∀ a,NativeActualTPointwiseSplit G.V₀ (nativeD5PublishedCentralOrderedAtlas K c i hi a)) ∧
    (∀ a,NativeActualTPointwiseSplit G.Vt (nativeD5PublishedCentralOrderedAtlas K c i hi a)) ∧
    (∀ a,NativeActualTPointwiseSplit G.T (nativeD5PublishedCompletedOrderedAtlas K c i hi a)) := by
  let ηt := nativeD5PublishedOldToCompletedUnitOfItsOwnTwoTensors81 K c i hi U G.T₁ G.T G.η₁ G.η₂
  let P : NativeD5WholeCentralSameOriginalUnits K c i hi
      (U:=U) (U₀:=U₀) (T:=G.T) (V₀:=G.V₀) (Vt:=G.Vt) :=
    nativeD5WholeCentralUnitsOfNamedAffinePullbacks K c i hi
      G.Awin η₀ G.η'₀ ηt G.η't G.aw₀ G.aw'₀ G.awt G.aw't
  have hc : P.oldToCompleted.IsCanonicalPullbackUnit :=
    nativeD5PublishedOldToCompletedUnitOfItsOwnTwoTensors_isCanonical81
      K c i hi U G.T₁ G.T G.η₁ G.η₂
      (nativeActualBundleTransportIsoUnit_isCanonical81 (nativeToIndependentOldRawIso K) U)
      G.hc₁ G.hc₂
      (nativeActualModuleDirectImageSectionUnit_iso_isCanonical81
        (nativeToPublishedIndependentCompleted K c i hi) G.T)
  have ht : P.completedToCentral.IsCanonicalPullbackUnit := G.hcTime
  have hZero : P.oldZero.IsCanonicalPullbackUnit := G.hcZero
  have hZeroTo : P.zeroToCentral.IsCanonicalPullbackUnit := G.hcZeroTo
  exact nativeD5OriginalChosenAllAtlasPointwiseFrames81 (P:=P)
    G.Aframes G.old G.η₁ G.hc₁ hc ht hZero hZeroTo

def ownD : NativeD5PublishedCompletedExactTraceInputs K c i hi G.T := by
  have point₂ : ∀ a,NativeActualTPointwiseSplit (nativeD5PublishedBundleAsNative K c i hi G.T)
      (nativeD5CompletedSixOrderedAtlas K c i hi a) := (ownFrames (G:=G)).2.2.1
  exact {tag0316 := G.tag0316
         point := point₂
         finiteEnd := G.finiteEnd
         traceZeroDuality := G.traceZero point₂}

theorem ownWitness (Kar : NativeActualOriginalKarMarkedChoice U) :
    Nonempty (NativeD5WholeCentralSameOriginalUnits.ActualPaperPhysicalCor85Witness81
      (ownP (G:=G)) (ownHC (G:=G)) Kar (ownD (G:=G)) (ownFrames (G:=G)).2.2.2.2.2) := by
  letI := G.oldCat
  letI := G.derCat
  letI := G.derPreadditive
  letI := G.embedAdd
  letI := G.embedReflects
  letI := G.q₀Cat
  letI := G.q₁Cat
  letI := G.q₂Cat
  letI := G.q₁Zero
  letI := G.q₂Zero
  letI := G.inclFaithful
  letI := G.inclZeros
  letI := G.addSref
  letI := G.modSref
  exact originalActualPaperPhysicalCor85WitnessFromOwnUAndActualCentralGD81
    (η₁:=G.η₁) (η₂:=G.η₂) (aff₁:=G.aff₁) (aff₂:=G.aff₂) (Kar:=Kar)
    G.Awin η₀ G.η'₀ G.η't G.aw₀ G.aw'₀ G.awt G.aw't G.hc₁ G.hc₂
    G.hcZero G.hcZeroTo G.hcTime G.Aframes G.old G.embedOld G.shiftsOld G.tiltsOld G.extOld
    G.tag0316 G.finiteEnd G.traceZero G.posGD G.scalarCentral G.centralZeroGD G.finite0
    G.embed G.shifts G.closedPB G.descent G.r G.FQ₀ G.FQ₁ G.FQ₂ G.SQ₀ G.SQ₁ G.SQ₂
    G.oldLink G.centralLink G.origin G.incl G.degreeRead G.shiftRead G.qcPush
    G.comparison G.Sref G.std

#print axioms ownWitness
end NativeOwnUCentralGDInputsForCor85
end HigherReconstruction.D5ActualAffine
end
