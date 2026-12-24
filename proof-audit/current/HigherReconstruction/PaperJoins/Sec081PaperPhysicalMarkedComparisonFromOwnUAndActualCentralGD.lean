import HigherReconstruction.PaperJoins.Sec081PaperPhysicalMarkedComparisonFromOwnUAndActualQCAffineLinks
import HigherReconstruction.PaperJoins.Sec081ActualZeroCartanEndAcyclicFromSameOriginalTimeCut
import HigherReconstruction.PaperJoins.Sec081ActualZeroCartanOwnGammaInputsFromSameNamedGD

/-! The actual central End acyclicity is a consequence of the original
two-stage signed Cech row and its literal time-cut comparison. Invoke named
proper crepant Grothendieck duality only AFTER this row is supplied.
The actual marked structural free column and its End reflexivity then
supply all three original section comparison ports. No auxiliary central
bundle, independent choice of old row, or assumed qGamma is used. -/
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
variable {K : Type u} [Field K] [CharZero K] {c i : K} {hi : i^2=-1}
variable [IsLocalRing (centralRing K)]
variable {U : (independentOldRawScheme K).Modules}
variable {U₀ : (independentOldZeroCartanScheme K).Modules}
variable {T₁ : (originalSixArcGlued K c).Modules}
variable {T : (publishedIndependentCompleted K c i hi).Modules}
variable {V₀ Vt : (publishedCompletedCentralSurface K c i hi).Modules}
variable (η₁ : NativeActualRelativeSectionUnit (originalSixArcToOld K c) (nativeD5IndependentOldTransportedBundle K U) T₁)
variable (η₂ : NativeActualRelativeSectionUnit (originalSixCompletedToArc K c i hi) T₁ (nativeD5PublishedBundleAsNative K c i hi T))
variable (aff₁ : η₁.AffineLocalTensorInput) (aff₂ : η₂.AffineLocalTensorInput)
variable (Kar : NativeActualOriginalKarMarkedChoice U)

/- Direct composition at the same P and its actual frame tuple. -/
include aff₁ aff₂ in
theorem originalActualPaper81PhysicalMarkedComparisonFromOwnUAndActualCentralGD81
    (Awin : NativeActualStacks01SDAffineBaseChange)
    (η₀ : NativeActualRelativeSectionUnit (independentOldZeroCartanToOld K) U U₀)
    (η'₀ : NativeActualRelativeSectionUnit (publishedWholeCentralToOldZero K c i hi) U₀ V₀)
    (η't : NativeActualRelativeSectionUnit (publishedCompletedCentralSurface_toGraph K c i hi) T Vt)
    (aw₀ : NativeActualStacks01I9ForChosenUnit η₀)
    (aw'₀ : NativeActualStacks01I9ForChosenUnit η'₀)
    (awt : NativeActualStacks01I9ForChosenUnit
      (nativeD5PublishedOldToCompletedUnitOfItsOwnTwoTensors81 K c i hi U T₁ T η₁ η₂))
    (aw't : NativeActualStacks01I9ForChosenUnit η't)
    (hc₁ : η₁.IsCanonicalPullbackUnit) (hc₂ : η₂.IsCanonicalPullbackUnit)
    (hcZero : η₀.IsCanonicalPullbackUnit) (hcZeroTo : η'₀.IsCanonicalPullbackUnit)
    (hcTime : η't.IsCanonicalPullbackUnit)
    (Aframes : NativeActualStacks03DOPullbackFrames81.{u})
    (old : NativeActualTPointwiseSplit U (⊤ : (independentOldRawScheme K).Opens))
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
    (tag0316 : AdicCompletionNoetherian0316.{u})
    (finiteEnd : letI := nativeActualGlobalEndBaseAlgebra (nativeActualContractionGammaHom (originalSixCompletedContraction K c i hi)) (nativeD5PublishedBundleAsNative K c i hi T)
      Module.Finite (Local.BaseRing c) (End (nativeD5PublishedBundleAsNative K c i hi T)))
    (traceZero : ∀ point : ∀ s,NativeActualTPointwiseSplit (nativeD5PublishedBundleAsNative K c i hi T) ((nativeD5CompletedSixOrderedAtlas K c i hi) s),
      letI := nativeActualGlobalEndBaseAlgebra (nativeActualContractionGammaHom (originalSixCompletedContraction K c i hi)) (nativeD5PublishedBundleAsNative K c i hi T)
      letI : ∀ s,Module (Local.BaseRing c) (NativeActualCechCovectorSlot (nativeD5CompletedSixOrderedAtlas K c i hi) (nativeD5PublishedBundleAsNative K c i hi T) s) :=
        fun s => nativeActualCechCovectorBaseModule (nativeActualContractionGammaHom (originalSixCompletedContraction K c i hi)) (nativeD5CompletedSixOrderedAtlas K c i hi) (nativeD5PublishedBundleAsNative K c i hi T) s
      Nonempty (Module.Dual (Local.BaseRing c) (End (nativeD5PublishedBundleAsNative K c i hi T)) ≃ₗ[(Local.BaseRing c)]
        ↥(nativeD5CompletedActualTraceZeroCycles K c i hi (nativeD5PublishedBundleAsNative K c i hi T) point)))
    (posGD : ∀ point : ∀ s,NativeActualTPointwiseSplit (nativeD5PublishedBundleAsNative K c i hi T) ((nativeD5CompletedSixOrderedAtlas K c i hi) s),
      letI : IsNoetherianRing (Local.BaseRing c) := actualD5CompletedTarget_noetherian_of_tag0316 c tag0316
      (nativeD5CompletedSixLocalizedFaces K c i hi (nativeD5PublishedBundleAsNative K c i hi T) point).NativeActualPositiveGrothendieckDualityInput81 (nativeActualContractionGammaHom (originalSixCompletedContraction K c i hi)) finiteEnd)
    (scalarCentral : Function.Bijective (nativeD5PublishedCentralGamma K c i hi))
    (centralZeroGD : ∀ point : ∀ a,NativeActualTPointwiseSplit V₀
        (nativeD5PublishedCentralOrderedAtlas K c i hi a),
      nativeActualOriginalAugmentedRow (nativeD5PublishedCentralCechFaces K c i hi V₀ point)
        (nativeD5PublishedCentralGamma K c i hi) →
      NativeD5PublishedCentralTraceZeroGD81 K c i hi V₀ point)
    (finite0 : letI := nativeActualGlobalEndBaseAlgebra (nativeD5PublishedCentralGamma K c i hi) V₀; Module.Finite (centralRing K) (End V₀))
    {Der : Type v} [Category.{w} Der] [Preadditive Der]
    (embed : (publishedCompletedCentralSurface K c i hi).Modules⥤Der)
    [Functor.Additive embed] [embed.ReflectsIsomorphisms]
    (shifts : ℤ→Der⥤Der)
    (closedPB : NativeClosedScalarPullback81.{u})
    (descent : NativePoneCompatibleRankOneDescent81 K)
    (r : Fin 4)
    {DQ₀ DQ₁ DQ₂ : Type v} [Category.{w} DQ₀] [Category.{w} DQ₁] [Category.{w} DQ₂]
    [HasZeroMorphisms DQ₁] [HasZeroMorphisms DQ₂]
    (FQ₀ : NativeActualQCModules (independentOldRawScheme K) ⥤ DQ₀)
    (FQ₁ : NativeActualQCModules (independentOldZeroCartanScheme K) ⥤ DQ₁)
    (FQ₂ : NativeActualQCModules (publishedCompletedCentralSurface K c i hi) ⥤ DQ₂)
    (SQ₀ : ℤ→DQ₀⥤DQ₀) (SQ₁ : ℤ→DQ₁⥤DQ₁) (SQ₂ : ℤ→DQ₂⥤DQ₂)
    (oldLink : NativeActualQCAdjacentDerivedData81 (independentOldZeroCartanToOld K)
      FQ₀ FQ₁ SQ₀ SQ₁
      ⟨U,nativeActualAffineQC_of_pointwiseSplit old⟩
      ⟨U₀,nativeActualAffineQC_of_pointwiseSplit
        (nativeActualPointwiseFrames_of_canonicalPullback81 Aframes η₀ hcZero old)⟩ η₀)
    (centralLink : ∀ f₀ : ∀ a,NativeActualTPointwiseSplit V₀
        (nativeD5PublishedCentralOrderedAtlas K c i hi a),
      NativeActualQCAdjacentDerivedData81 (publishedWholeCentralToOldZero K c i hi)
        FQ₁ FQ₂ SQ₁ SQ₂
        ⟨U₀,nativeActualAffineQC_of_pointwiseSplit
          (nativeActualPointwiseFrames_of_canonicalPullback81 Aframes η₀ hcZero old)⟩
        (originalCentralActualBundleQC81 c i hi V₀ f₀) η'₀)
    (origin : Detects SQ₀ (FQ₀.obj ⟨U,nativeActualAffineQC_of_pointwiseSplit old⟩))
    (incl : DQ₂⥤Der) [incl.Faithful] [incl.PreservesZeroMorphisms]
    (degreeRead : FQ₂ ⋙ incl ≅ (nativeActualAffineQC (publishedCompletedCentralSurface K c i hi)).ι ⋙ embed)
    (shiftRead : ∀ n, SQ₂ n ⋙ incl ≅ incl ⋙ shifts n)
    (qcPush : NativeClosedDirectImageAffineQC81.{u})
    (comparison : NativeCentralExceptionalPoneAffineCechComparison81 c i hi r embed shifts)
    (Sref : Moment.V→Type u) [∀ j, AddCommGroup (Sref j)]
    [∀ j, Module (centralRing K) (Sref j)] (std : Classification (centralRing K) Sref) :
    let ηt := nativeD5PublishedOldToCompletedUnitOfItsOwnTwoTensors81 K c i hi U T₁ T η₁ η₂
    let P : NativeD5WholeCentralSameOriginalUnits K c i hi
      (U:=U) (U₀:=U₀) (T:=T) (V₀:=V₀) (Vt:=Vt) :=
      nativeD5WholeCentralUnitsOfNamedAffinePullbacks K c i hi
        Awin η₀ η'₀ ηt η't aw₀ aw'₀ awt aw't
    let hc : P.oldToCompleted.IsCanonicalPullbackUnit :=
      nativeD5PublishedOldToCompletedUnitOfItsOwnTwoTensors_isCanonical81
        K c i hi U T₁ T η₁ η₂
        (nativeActualBundleTransportIsoUnit_isCanonical81 (nativeToIndependentOldRawIso K) U)
        hc₁ hc₂
        (nativeActualModuleDirectImageSectionUnit_iso_isCanonical81 (nativeToPublishedIndependentCompleted K c i hi) T)
    let frames := nativeD5OriginalChosenAllAtlasPointwiseFrames81 Aframes old η₁ hc₁
      P hc hcTime hcZero hcZeroTo
    let D : NativeD5PublishedCompletedExactTraceInputs K c i hi T := {
      tag0316 := tag0316
      point := frames.2.2.1
      finiteEnd := finiteEnd
      traceZeroDuality := traceZero frames.2.2.1 }
    let j₀ := P.originalActualPulledStructureInclusion81 Kar
    let p₀ := P.originalActualPulledStructureProjection81 hc Kar
    let sp := P.originalActualPulledStructureSplit81 hc Kar
    let M₀ := NativeD5PublishedCompletedMarkedComplement K c i hi j₀ p₀ sp
    letI := nativeD5PublishedCompletedComplementModule K c i hi j₀ p₀ sp
    letI := nativeD5PublishedCompletedComplementGround K c i hi j₀ p₀ sp
    letI := nativeD5PublishedCompletedComplementGround_tower K c i hi j₀ p₀ sp
    letI := P.originalActualPublishedAmbientComplementModule81 hc Kar
    letI := P.originalActualPublishedAmbientComplementTower81 hc Kar
    ∃ cut : NativeD5PublishedActualCentralMarkedTimeCut K c i hi T Vt,
      NativeD5PublishedCentralCutReadsOriginal K c i hi frames.2.2.2.2.2 P.completedToCentral
        (originalActualCompletedToCentralAffineOnPublishedAtlas81 P) cut ∧
      (let A₀ := P.originalActualPublishedReducedKarSections81 hc Kar cut
       letI : ∀ j,Module (centralRing K) (A₀ j) := fun j =>
         nativeActualGlobalSectionBaseModule (nativeD5PublishedCentralGamma K c i hi) (P.originalActualPublishedReducedKarSummand81 hc Kar cut j).summand
       Result c M₀ ∧ Classification (centralRing K) A₀ ∧
         Restriction.McKay (P.originalSixKarMarkOnCompletedSheaf81 hc Kar) ∧
         Nonempty (MarkedComparison (P.originalActualPublishedCompletedStableSymbols81 hc Kar D) A₀
           (HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Fibre.arrows (0:K)))) := by
  intro ηt P hc frames D j₀ p₀ sp M₀
  have augmented := nativeD5OriginalSixAugmented_fromSameTilting K
    (nativeD5IndependentOldTransportedBundle K U) frames.1 embedOld tiltsOld (extOld frames.1)
  have sameT := (nativeD5PublishedCompletedAugmentedAndEndExactFromOwnTwoTensors81 K c i hi
    (nativeD5IndependentOldTransportedBundle K U) T₁ T η₁ η₂ aff₁ aff₂
    frames.1 frames.2.1 frames.2.2.1 frames.2.2.2.2.2 augmented).2
  have zeroRow := originalActualCentralZeroEndAcyclicFromSameTimePath81 P
    frames.2.2.2.1 frames.2.2.2.2.1 frames.2.2.2.2.2
    (originalActualCompletedToCentralAffineOnPublishedAtlas81 P) sameT
  have cg := P.originalActualZeroCartanOwnGammaInputsFromSameNamedGD81
    frames.2.2.2.1 Kar tag0316 finite0 (centralZeroGD frames.2.2.2.1 zeroRow)
  exact originalActualPaper81PhysicalMarkedComparisonFromOwnUAndActualQCAffineLinks81
    (η₁:=η₁) (η₂:=η₂) (aff₁:=aff₁) (aff₂:=aff₂) (Kar:=Kar)
    Awin η₀ η'₀ η't aw₀ aw'₀ awt aw't hc₁ hc₂
    hcZero hcZeroTo hcTime Aframes old embedOld shiftsOld tiltsOld extOld
    tag0316 finiteEnd traceZero posGD scalarCentral cg.1 cg.2.1 cg.2.2 finite0
    embed shifts closedPB descent r FQ₀ FQ₁ FQ₂ SQ₀ SQ₁ SQ₂ oldLink centralLink
    origin incl degreeRead shiftRead qcPush comparison Sref std

#print axioms originalActualPaper81PhysicalMarkedComparisonFromOwnUAndActualCentralGD81
end HigherReconstruction.D5ActualAffine
end
