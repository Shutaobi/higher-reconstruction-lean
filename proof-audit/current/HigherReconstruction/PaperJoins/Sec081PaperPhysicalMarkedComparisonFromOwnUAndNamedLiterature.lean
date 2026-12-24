import HigherReconstruction.PaperJoins.Sec081ActualQCTestSamePPhysicalMarkedComparisonFromOwnTensorAndCanonicalTimeCut
import HigherReconstruction.PaperJoins.Sec081PublishedCompositeUnitConstruction
import HigherReconstruction.PaperJoins.Sec081ActualAllSixAtlasFramesFromOriginalLocalFree
import HigherReconstruction.PaperJoins.Sec081ActualZeroCartanOppositeMarkedDictionaryOwnGamma
import D5ActualWholeCentralUnitsFromNamedAffines
import D5ActualOriginalSixAugmentedFromTilting
import HigherReconstruction.FZFibre

/-! The same original chosen U and its canonical tensor maps produce the
actual P, its entire atlas framing, its augmented Cech row, and its
literal central opposite marked End dictionary. The output uses P's own
actual time cut, the same physical complement, and the actual common zero-parameter
ordinary presentation. Only the named literature inputs on these exact
objects remain, including the local QC exceptional test. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory IsLocalRing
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

/- Literal specialization: no independent P, old augmented row, pointwise
atlas frames, opposite marked End dictionary, or Presented diagram. The
remaining input comparisons quantify only over proof witnesses of the
specific actual frames on the same sheaf. -/
include aff₁ aff₂ in
theorem originalActualPaper81PhysicalMarkedComparisonFromOwnUAndNamedLiterature81
    (Awin : NativeActualStacks01SDAffineBaseChange)
    (η₀ : NativeActualRelativeSectionUnit (independentOldZeroCartanToOld K) U U₀)
    (η'₀ : NativeActualRelativeSectionUnit (publishedWholeCentralToOldZero K c i hi) U₀ V₀)
    (η't : NativeActualRelativeSectionUnit (publishedCompletedCentralSurface_toGraph K c i hi) T Vt)
    (aw₀ : NativeActualStacks01I9ForChosenUnit η₀)
    (aw'₀ : NativeActualStacks01I9ForChosenUnit η'₀)
    (awt : NativeActualStacks01I9ForChosenUnit
      (nativeD5PublishedOldToCompletedUnitOfItsOwnTwoTensors81 K c i hi U T₁ T η₁ η₂))
    (aw't : NativeActualStacks01I9ForChosenUnit η't)
    (hcIsoOld : (nativeActualBundleTransportIsoUnit (nativeToIndependentOldRawIso K) U).IsCanonicalPullbackUnit)
    (hc₁ : η₁.IsCanonicalPullbackUnit) (hc₂ : η₂.IsCanonicalPullbackUnit)
    (hcIsoCompleted : (nativeActualModuleDirectImageSectionUnit (nativeToPublishedIndependentCompleted K c i hi).inv T).IsCanonicalPullbackUnit)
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
    (reflexiveCentral : letI := nativeActualGlobalSectionBaseModule (nativeD5PublishedCentralGamma K c i hi) V₀
      Module.IsReflexive (centralRing K) (NativeActualGlobalSections V₀))
    (dualReflexiveCentral : letI := nativeActualGlobalSectionBaseModule (nativeD5PublishedCentralGamma K c i hi) V₀
      Module.IsReflexive (centralRing K) (Module.Dual (centralRing K) (NativeActualGlobalSections V₀)))
    (qGammaCentral : Function.Bijective (nativeActualGlobalEndPush (nativeD5PublishedCentralGamma K c i hi) V₀))
    (finite0 : letI := nativeActualGlobalEndBaseAlgebra (nativeD5PublishedCentralGamma K c i hi) V₀; Module.Finite (centralRing K) (End V₀))
    {Der : Type v} [Category.{w} Der] [Preadditive Der]
    (embed : (publishedCompletedCentralSurface K c i hi).Modules⥤Der)
    [Functor.Additive embed] [embed.ReflectsIsomorphisms]
    (shifts : ℤ→Der⥤Der)
    (closedPB : NativeClosedScalarPullback81.{u})
    (descent : NativePoneCompatibleRankOneDescent81 K)
    (r : Fin 4)
    (detect : NativeCentralExceptionalPoneTestDetection81 c i hi r embed shifts V₀)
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
        K c i hi U T₁ T η₁ η₂ hcIsoOld hc₁ hc₂ hcIsoCompleted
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
  letI := nativeActualGlobalSectionBaseModule (nativeD5PublishedCentralGamma K c i hi) V₀
  letI := nativeActualGlobalEndBaseAlgebra (nativeD5PublishedCentralGamma K c i hi) V₀
  let N := Module.Dual (centralRing K) (NativeActualGlobalSections V₀)
  obtain ⟨refN,l,v,φ,lv,free⟩ := P.originalZeroCartanOppositeMarkedDictionaryOfOwnGamma81
    frames.2.2.2.1 Kar scalarCentral reflexiveCentral dualReflexiveCentral qGammaCentral
  letI : Module.IsReflexive (centralRing K) N := refN
  exact originalActualSamePPhysicalMarkedComparisonFromOwnTensorAndCanonicalTimeCutActualQCTest81
    η₁ η₂ aff₁ aff₂ frames.1 frames.2.1 frames.2.2.1 augmented P
    frames.2.2.2.1 frames.2.2.2.2.1 frames.2.2.2.2.2 Kar D hc
    hc₁ hc₂ rfl hcTime l v lv φ free finite0 embed shifts closedPB descent r detect comparison
    Sref std (posGD frames.2.2.1)
    (HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Fibre.presented (0:K))

#print axioms originalActualPaper81PhysicalMarkedComparisonFromOwnUAndNamedLiterature81
end HigherReconstruction.D5ActualAffine
end
