import HigherReconstruction.PaperJoins.Sec081ActualCompletedMcKayFiniteFrameSameNative
import HigherReconstruction.PaperJoins.Sec081ActualPublishedSameCanonicalComplementFullResult
import HigherReconstruction.PaperJoins.Sec081ActualPublishedOwnTimeCentralAndNamedAtlasColumns
import HigherReconstruction.PaperJoins.Sec081ActualFinalIdentifiedSameOriginalTwoTensors
import D5ActualPublishedCompletedTimeOnCech

/-! The same original completed complement has its own MCM Result
and its own ordinary Identified symbols. The input completed McKay
frame is the actual six P/Kar marks on that same T, as supplied by
originalActualSamePClassColumnsAndCompletedFrame81. No arbitrary
ordinary identification or independent complement is accepted. -/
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
open HigherReconstruction.D5Contact.Formal.Geometry.Fibre
open HigherReconstruction.D5Contact.Formal.Geometry.Generation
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
attribute [local instance] centralAlg local_ring HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.noeth Disk.Ordered.scalars Fibre.MF.scalars
variable {K : Type u} [Field K] [CharZero K] {c i : K} {hi : i^2=-1}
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

include aff₁ aff₂ point₀ point₁ point₂ augmented hc in
theorem originalActualSamePResultAndIdentified81
    (hc₁ : η₁.IsCanonicalPullbackUnit) (hc₂ : η₂.IsCanonicalPullbackUnit)
    (sameUnit : P.oldToCompleted=nativeD5PublishedOldToCompletedUnitOfItsOwnTwoTensors81 K c i hi U T₁ T η₁ η₂)
    (posGD : letI : IsNoetherianRing Rloc := actualD5CompletedTarget_noetherian_of_tag0316 c D.tag0316
      (nativeD5CompletedSixLocalizedFaces K c i hi (nativeD5PublishedBundleAsNative K c i hi T) D.point).NativeActualPositiveGrothendieckDualityInput81 aN D.finiteEnd)
    (ex : ∀ n : ℕ,Function.Exact
      ((nativeD5CompletedSixLocalizedFaces K c i hi (nativeD5PublishedBundleAsNative K c i hi T) D.point).signedEndDelta aN n)
      ((nativeD5CompletedSixLocalizedFaces K c i hi (nativeD5PublishedBundleAsNative K c i hi T) D.point).signedEndDelta aN (n+1)))
    (mckT : Restriction.McKay (P.originalSixKarMarkOnCompletedSheaf81 hc Kar)) :
    letI := nativeD5PublishedCompletedComplementModule K c i hi j₀ p₀ sp
    letI := nativeD5PublishedCompletedComplementGround K c i hi j₀ p₀ sp
    letI := nativeD5PublishedCompletedComplementGround_tower K c i hi j₀ p₀ sp
    Result c M₀ ∧ Identified (P.originalActualPublishedCompletedStableSymbols81 hc Kar D) := by
  letI := nativeD5PublishedCompletedComplementModule K c i hi j₀ p₀ sp
  letI := nativeD5PublishedCompletedComplementGround K c i hi j₀ p₀ sp
  letI := nativeD5PublishedCompletedComplementGround_tower K c i hi j₀ p₀ sp
  obtain ⟨_,result⟩ := actualD5PublishedOwnCanonicalComplementMCMFromSameCrepantDuality81
    K c i hi j₀ p₀ sp D posGD ex (P.originalSixKarMarkOnCompletedSheaf81 hc Kar) mckT
  exact ⟨result,originalActualPublishedIdentifiedFromItsOwnOriginalTwoTensors81
    η₁ η₂ aff₁ aff₂ point₀ point₁ point₂ augmented P Kar D hc hc₁ hc₂ sameUnit result⟩

#print axioms originalActualSamePResultAndIdentified81
end HigherReconstruction.D5ActualAffine
end
