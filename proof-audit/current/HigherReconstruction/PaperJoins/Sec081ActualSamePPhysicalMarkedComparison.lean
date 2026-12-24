import HigherReconstruction.PaperJoins.Sec081ActualSamePClassColumnsAndCompletedFrame
import HigherReconstruction.PaperJoins.Sec081ActualSamePResultAndIdentified
import HigherReconstruction.PaperJoins.Sec081ActualSamePWiredOfNamedCentralAndColumns
import HigherReconstruction.PaperJoins.Sec081MarkedComparisonAndPinnedExhibitsFromActualClosure

/-! The actual same P physical terminal, from the separately checked
own class/columns/frame, own Result/Identified, and direct own Wiring
on the literal original Atlas. The actual Result and frame are also
returned for subsequent geometric use. No separate model, chosen
ordinary label, or arbitrary intermediate witness is assumed. -/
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
attribute [local instance] Disk.tower Transfer.disk_finite Disk.fibre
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

include aff₁ aff₂ point₀ point₁ point₂ augmented f₀ ft fT cut hc in
theorem originalActualSamePPhysicalMarkedComparison81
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
    (shifts : ℤ→Der⥤Der) (detect : Detects shifts (embed.obj V₀))
    (closedPB : NativeClosedScalarPullback81.{u})
    (descent : NativePoneCompatibleRankOneDescent81 K)
    (r : Fin 4) (comparison : NativeCentralExceptionalPoneAffineCechComparison81 c i hi r embed shifts)
    (Sref : Moment.V→Type u) [∀ j, AddCommGroup (Sref j)]
    [∀ j, Module S₀ (Sref j)] (std : Classification S₀ Sref)
    (posGD : letI : IsNoetherianRing Rloc := actualD5CompletedTarget_noetherian_of_tag0316 c D.tag0316
      (nativeD5CompletedSixLocalizedFaces K c i hi (nativeD5PublishedBundleAsNative K c i hi T) D.point).NativeActualPositiveGrothendieckDualityInput81 aN D.finiteEnd)
    (ex : ∀ n : ℕ,Function.Exact
      ((nativeD5CompletedSixLocalizedFaces K c i hi (nativeD5PublishedBundleAsNative K c i hi T) D.point).signedEndDelta aN n)
      ((nativeD5CompletedSixLocalizedFaces K c i hi (nativeD5PublishedBundleAsNative K c i hi T) D.point).signedEndDelta aN (n+1)))
    (oldAug : NativeD5WholeCentralSameOriginalUnits.actualPublishedAugmentationOwnAtlas81 fT)
    {B : Type u} [Ring B] [Algebra K B]
    {d : Diagram (0 : Weyl.Vec K) B} (presented : Presented d) :
    letI := nativeD5PublishedCompletedComplementModule K c i hi j₀ p₀ sp
    letI := nativeD5PublishedCompletedComplementGround K c i hi j₀ p₀ sp
    letI := nativeD5PublishedCompletedComplementGround_tower K c i hi j₀ p₀ sp
    letI := P.originalActualPublishedAmbientComplementModule81 hc Kar
    letI := P.originalActualPublishedAmbientComplementTower81 hc Kar
    letI : ∀ j,Module S₀ (A₀ j) := fun j =>
      nativeActualGlobalSectionBaseModule aC (P.originalActualPublishedReducedKarSummand81 hc Kar cut j).summand
    Result c M₀ ∧ Classification S₀ A₀ ∧
      Restriction.McKay (P.originalSixKarMarkOnCompletedSheaf81 hc Kar) ∧
      Nonempty (MarkedComparison (P.originalActualPublishedCompletedStableSymbols81 hc Kar D) A₀ d) := by
  letI := nativeD5PublishedCompletedComplementModule K c i hi j₀ p₀ sp
  letI := nativeD5PublishedCompletedComplementGround K c i hi j₀ p₀ sp
  letI := nativeD5PublishedCompletedComplementGround_tower K c i hi j₀ p₀ sp
  letI := P.originalActualPublishedAmbientComplementModule81 hc Kar
  letI := P.originalActualPublishedAmbientComplementTower81 hc Kar
  letI : ∀ j,Module S₀ (A₀ j) := fun j =>
    nativeActualGlobalSectionBaseModule aC (P.originalActualPublishedReducedKarSummand81 hc Kar cut j).summand
  obtain ⟨classA,onColumns,mckT⟩ := originalActualSamePClassColumnsAndCompletedFrame81
    η₁ η₂ aff₁ aff₂ point₀ point₁ point₂ augmented P f₀ ft fT cut Kar D hc
    hc₁ hc₂ sameUnit ht aff read l v lv φ free finite0 embed shifts detect closedPB descent r comparison
    Sref std oldAug
  obtain ⟨result,identified⟩ := originalActualSamePResultAndIdentified81
    η₁ η₂ aff₁ aff₂ point₀ point₁ point₂ augmented P Kar D hc
    hc₁ hc₂ sameUnit posGD ex mckT
  have wired (Umodel : P.actualSamePAmbientModel81 hc Kar)
      (q : P.actualSamePAmbientCut81 hc Kar Umodel) :
      P.actualSamePWiredOutcome81 hc Kar D cut Umodel q :=
    P.originalActualSamePWiredOfNamedCentralAndColumns81 hc Kar D fT cut oldAug onColumns Umodel q
  exact ⟨result,classA,mckT,
    originalMarkedComparisonFromActuallyClosedInputs81 (K:=K) (c:=c)
      (M:=M₀) (s:=P.originalActualPublishedCompletedStableSymbols81 hc Kar D)
      (A:=A₀) (P:=B) (D:=d) result identified wired classA presented⟩

#print axioms originalActualSamePPhysicalMarkedComparison81
end HigherReconstruction.D5ActualAffine
end
