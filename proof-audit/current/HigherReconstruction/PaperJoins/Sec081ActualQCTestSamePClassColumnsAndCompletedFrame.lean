import HigherReconstruction.PaperJoins.Sec081ActualQCTestZeroCartanAllSixSameGeometry
import HigherReconstruction.PaperJoins.Sec081ActualOldTensorSameZeroCartanAllOriginalReads
import HigherReconstruction.PaperJoins.Sec081ActualCompletedMcKayFiniteFrameSameNative
import HigherReconstruction.PaperJoins.Sec081ActualZeroCartanOwnLiteralOnColumns
import HigherReconstruction.PaperJoins.Sec081ActualPublishedOwnTimeCentralAndNamedAtlasColumns
import D5ActualPublishedCompletedTimeOnCech

/-! Actual same-object continuation with generator detection restricted to the
literal QC exceptional line test. The accepted conclusion and all other
proof data are unchanged. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory IsLocalRing
open HigherReconstruction.D5Contact.Formal.Geometry
open HigherReconstruction.D5Contact.Formal.Geometry.Affine ChartLift
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMArcManuscriptCoordinates
open HigherReconstruction.D5Contact.Formal.Geometry.Cech Time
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
universe u v w
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 350000
attribute [local instance] centralAlg local_ring HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.noeth Disk.Ordered.scalars Fibre.MF.scalars central_local
variable {K : Type u} [Field K] [CharZero K] {c i : K} {hi : i^2=-1}
variable [IsLocalRing (centralRing K)]
variable {U : (independentOldRawScheme K).Modules}
variable {U₀ : (independentOldZeroCartanScheme K).Modules}
variable {T₁ : (originalSixArcGlued K c).Modules}
variable {T : (publishedIndependentCompleted K c i hi).Modules}
variable {V₀ Vt : (publishedCompletedCentralSurface K c i hi).Modules}
local notation "Rloc" => Local.BaseRing c
local notation "S₀" => centralRing K
local notation "aC" => nativeD5PublishedCentralGamma K c i hi
local notation "α" => nativeD5PublishedCompletedGammaForTimeCut K c i hi
variable (η₁ : NativeActualRelativeSectionUnit (originalSixArcToOld K c) (nativeD5IndependentOldTransportedBundle K U) T₁)
variable (η₂ : NativeActualRelativeSectionUnit (originalSixCompletedToArc K c i hi) T₁ (nativeD5PublishedBundleAsNative K c i hi T))
variable (aff₁ : η₁.AffineLocalTensorInput) (aff₂ : η₂.AffineLocalTensorInput)
variable (point₀ : ∀ a,NativeActualTPointwiseSplit (nativeD5IndependentOldTransportedBundle K U) (nativeD5OriginalSixOrderedAtlas K a))
variable (point₁ : ∀ a,NativeActualTPointwiseSplit T₁ (nativeD5ArcSixOrderedAtlas K c a))
variable (point₂ : ∀ a,NativeActualTPointwiseSplit (nativeD5PublishedBundleAsNative K c i hi T) (nativeD5CompletedSixOrderedAtlas K c i hi a))
variable (augmented : nativeActualOriginalAugmentedRow
  (nativeD5OriginalSixLocalizedFaces K (nativeD5IndependentOldTransportedBundle K U) point₀)
  (nativeActualContractionGammaHom (nativeD5SixToActualCartan K)))
variable (P : NativeD5WholeCentralSameOriginalUnits K c i hi
  (U:=U) (U₀:=U₀) (T:=T) (V₀:=V₀) (Vt:=Vt))
variable (f₀ : ∀ a,NativeActualTPointwiseSplit V₀ (nativeD5PublishedCentralOrderedAtlas K c i hi a))
variable (ft : ∀ a,NativeActualTPointwiseSplit Vt (nativeD5PublishedCentralOrderedAtlas K c i hi a))
variable (fT : ∀ a,NativeActualTPointwiseSplit T (nativeD5PublishedCompletedOrderedAtlas K c i hi a))
variable (cut : NativeD5PublishedActualCentralMarkedTimeCut K c i hi T Vt)
variable (Kar : NativeActualOriginalKarMarkedChoice U)


variable (D : NativeD5PublishedCompletedExactTraceInputs K c i hi T)
variable (hc : P.oldToCompleted.IsCanonicalPullbackUnit)
local notation "aN" => nativeActualContractionGammaHom (originalSixCompletedContraction K c i hi)
local notation "aP" => nativeActualContractionGammaHom (publishedIndependentCompletedContraction K c i hi)
local notation "O" => nativeD5PublishedCompletedOrderedAtlas K c i hi
local notation "C₀" => NativeActualCechEndSlot O T
local notation "j₀" => P.originalActualPulledStructureInclusion81 Kar
local notation "p₀" => P.originalActualPulledStructureProjection81 hc Kar
local notation "sp" => P.originalActualPulledStructureSplit81 hc Kar
local notation "M₀" => NativeD5PublishedCompletedMarkedComplement K c i hi j₀ p₀ sp
local notation "A₀" => P.originalActualPublishedReducedKarSections81 hc Kar cut

include aff₁ aff₂ point₀ point₁ point₂ augmented f₀ ft fT cut hc D in
theorem originalActualSamePClassColumnsAndCompletedFrameActualQCTest81
    (hc₁ : η₁.IsCanonicalPullbackUnit) (hc₂ : η₂.IsCanonicalPullbackUnit)
    (sameUnit : P.oldToCompleted=nativeD5PublishedOldToCompletedUnitOfItsOwnTwoTensors81 K c i hi U T₁ T η₁ η₂)
    (ht : P.completedToCentral.IsCanonicalPullbackUnit)
    (aff : ∀ s : Finset (Fin 6),s.Nonempty→P.completedToCentral.IsActualAffineBaseChange
      (nativeAtlasFiniteIntersection (nativeD5PublishedCompletedOrderedAtlas K c i hi) s))
    (read : NativeD5PublishedCentralCutReadsOriginal K c i hi fT P.completedToCentral aff cut)
    {N : Type u} [AddCommGroup N] [Module S₀ N] [Module.IsReflexive S₀ N]
    (l : N→ₗ[S₀]S₀) (v : N) (lv : l v=1)
    (φ : letI := nativeActualGlobalEndBaseAlgebra aC V₀
      End V₀≃ₐ[S₀](Module.End S₀ N)ᵐᵒᵖ)
    (free : φ (P.actualCentralOrigZeroMark f₀ Kar.unit Kar.projection)=MulOpposite.op (originalMarkedRankOneOp81 l v))
    (finite0 : letI := nativeActualGlobalEndBaseAlgebra aC V₀; Module.Finite S₀ (End V₀))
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
    [∀ j, Module S₀ (Sref j)] (std : Classification S₀ Sref)
    (oldAug : NativeD5WholeCentralSameOriginalUnits.actualPublishedAugmentationOwnAtlas81 fT) :
    letI : ∀ j,Module S₀ (A₀ j) := fun j =>
      nativeActualGlobalSectionBaseModule aC (P.originalActualPublishedReducedKarSummand81 hc Kar cut j).summand
    Classification S₀ A₀ ∧ P.originalActualPublishedOwnOnColumns81 hc Kar fT cut ∧
      Restriction.McKay (P.originalSixKarMarkOnCompletedSheaf81 hc Kar) := by
  letI : ∀ j,Module S₀ (A₀ j) := fun j =>
    nativeActualGlobalSectionBaseModule aC (P.originalActualPublishedReducedKarSummand81 hc Kar cut j).summand
  letI := nativeD5IndependentOldAmbientEndAlgebraForTime K U i
  letI := nativeActualOldCartanEndAlgebra U
  letI := nativeActualGlobalEndBaseAlgebra aC V₀
  letI := nativeActualGlobalEndBaseAlgebra aC Vt
  letI := nativeActualGlobalEndBaseAlgebra aP T
  letI := nativeActualCentralGlobalEndKAlgebra81 c i hi V₀
  letI : IsNoetherianRing Rloc := actualD5CompletedTarget_noetherian_of_tag0316 c D.tag0316
  letI := nativeActualGlobalEndBaseAlgebra aN (nativeD5PublishedBundleAsNative K c i hi T)
  letI := D.finiteEnd
  let ψ := nativeD5PublishedEndAsNativeAlgEquiv K c i hi T
  have finiteT : Module.Finite Rloc (End T) := Module.Finite.of_surjective ψ.symm.toLinearMap ψ.symm.surjective
  let eZero := nativeActualOldTensorToSameZeroCartanCompletedEnd81
    η₁ η₂ aff₁ aff₂ point₀ point₁ point₂ augmented P f₀ ft cut
  have eReads (x : End U) : eZero ((1:S₀)⊗ₜ[Ambient K]x)=P.actualCentralOrigZeroEndHom f₀ x :=
    nativeActualOldTensorToSameZeroCartanCompletedEnd_reads81
      η₁ η₂ aff₁ aff₂ point₀ point₁ point₂ augmented P f₀ ft cut
      hc₁ hc₂ sameUnit hc ht fT aff read x
  obtain ⟨χ,labels,nil⟩ := P.originalZeroCartanActualAllSixCharactersAndJointNilFromOriginalGeometryActualQCTest81
    f₀ Kar eZero eReads l v lv φ free finite0 embed shifts closedPB descent r detect comparison
  letI : ∀ s,Algebra Rloc (C₀ s) := fun s =>
    nativeActualEndOnOpenBaseAlgebra aP (nativeAtlasFiniteIntersection O s) T
  have regular : Time.Regular (timeMap c).t (Slots C₀ 1) ∧ Time.Regular (timeMap c).t (Slots C₀ 2) :=
    ⟨nativeD5PublishedCompletedTime_regularInSameSlots K c i hi T fT 1,
      nativeD5PublishedCompletedTime_regularInSameSlots K c i hi T fT 2⟩
  obtain ⟨_,classA,onColumns⟩ := P.originalActualZeroCartanClassifiesOwnLiteralTimeCutSummandsAndOnColumns81
    f₀ ft fT Kar eZero eReads l v lv φ free finite0 Sref std χ labels nil hc ht cut aff read oldAug regular
  have mckT := originalActualCompletedMcKayFromOwnZeroCartanCharacters81
    η₁ η₂ aff₁ aff₂ point₀ point₁ point₂ augmented P f₀ ft fT cut Kar
    hc₁ hc₂ sameUnit hc ht aff read finite0 finiteT χ labels nil
  exact ⟨classA,onColumns,mckT⟩

#print axioms originalActualSamePClassColumnsAndCompletedFrameActualQCTest81
end HigherReconstruction.D5ActualAffine
end
