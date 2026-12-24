import HigherReconstruction.PaperJoins.Sec081NativeIndependentOldTwoTensorFullPublishedEnd
import HigherReconstruction.PaperJoins.Sec081ActualPublishedStableSymbolsIdentifiedOwnTensorEnd
import HigherReconstruction.PaperJoins.Sec081ActualPublishedCompositeSameNativeEndReads
import HigherReconstruction.PaperJoins.Sec081ActualUnitEndReadCompose

/-! The actual literal marked ordinary stable algebra for the original
published family, using its very own two geometric pullbacks and
canonical old-to-completed unit. This discharges the e/reads interface
by the constructed End, rather than adding a chosen comparison. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry
open HigherReconstruction.D5Contact.Formal.Geometry.Affine
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMArcManuscriptCoordinates
open HigherReconstruction.D5Contact.Formal.GenericDoubleRoot HigherReconstruction.D5Contact.Formal.Singular
open HROriginalKMIndependentOldRawAtlas HROriginalSecondSixthGlue HROriginalFirstWire
open HROriginalKMSixArcGlued HROriginalKMSixArcToOld
open HROriginalKMSixCompletedGlued HROriginalKMSixCompletedToArc
open HROriginalPublishedIndependentCompleted HROriginalPublishedCentralCut
open HROriginalKMOriginalCartanBase HROriginalKMArcGammaTarget
open HROriginalKMNamedSixFaithfulTarget HROriginalKMSixArcContraction HROriginalKMSixCompletedContraction HROriginalKMOriginalArcChartCompletedRings HROriginalKMActualOriginalCompletionFlat
open Moment.Transfer Moment.Transfer.GeometryMap
open scoped TensorProduct
universe u
set_option autoImplicit false
set_option maxRecDepth 11000
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 150000
variable {K : Type u} [Field K] [CharZero K] {c i : K} {hi : i^2=-1}
variable {U : (independentOldRawScheme K).Modules}
variable {U₀ : (independentOldZeroCartanScheme K).Modules}
variable {T₁ : (originalSixArcGlued K c).Modules}
variable {T : (publishedIndependentCompleted K c i hi).Modules}
variable {V₀ Vt : (publishedCompletedCentralSurface K c i hi).Modules}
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
variable (Kar : NativeActualOriginalKarMarkedChoice U)
variable (D : NativeD5PublishedCompletedExactTraceInputs K c i hi T)
variable (hc : P.oldToCompleted.IsCanonicalPullbackUnit)
local notation "j₀" => P.originalActualPulledStructureInclusion81 Kar
local notation "p₀" => P.originalActualPulledStructureProjection81 hc Kar
local notation "sp" => P.originalActualPulledStructureSplit81 hc Kar
local notation "M₀" => NativeD5PublishedCompletedMarkedComplement K c i hi j₀ p₀ sp

private theorem sameChosenCanonicalUnitEnd81
    {X Y : Scheme.{u}} {g : Y⟶X} {A : X.Modules} {B : Y.Modules}
    {η ξ : NativeActualRelativeSectionUnit g A B} (eq : η=ξ)
    (hη : η.IsCanonicalPullbackUnit) (hξ : ξ.IsCanonicalPullbackUnit) (x : End A) :
    η.originalCanonicalEndRingHom81 hη x=ξ.originalCanonicalEndRingHom81 hξ x := by
  cases eq
  rfl

include aff₁ aff₂ point₀ point₁ point₂ augmented in
theorem originalActualPublishedIdentifiedFromItsOwnOriginalTwoTensors81
    (hc₁ : η₁.IsCanonicalPullbackUnit) (hc₂ : η₂.IsCanonicalPullbackUnit)
    (sameUnit : P.oldToCompleted=nativeD5PublishedOldToCompletedUnitOfItsOwnTwoTensors81 K c i hi U T₁ T η₁ η₂)
    (result : letI := nativeD5PublishedCompletedComplementModule K c i hi j₀ p₀ sp
      Result c M₀) :
    letI : Algebra (Local.BaseRing c) (End T) := nativeActualGlobalEndBaseAlgebra
      (nativeActualContractionGammaHom (publishedIndependentCompletedContraction K c i hi)) T
    letI := nativeD5PublishedCompletedComplementModule K c i hi j₀ p₀ sp
    letI := nativeD5PublishedCompletedComplementGround K c i hi j₀ p₀ sp
    letI := nativeD5PublishedCompletedComplementGround_tower K c i hi j₀ p₀ sp
    Identified (P.originalActualPublishedCompletedStableSymbols81 hc Kar D) := by
  letI := originalWireArcDiskAlgebra c
  letI := completedOriginalTargetAlgebra c
  letI := nativeActualOldCartanEndAlgebra U
  letI := nativeD5OriginalIndependentFirstArcSurfaceAlgebra81 K c i hi U T₁ T η₁ η₂ aff₁ aff₂ point₀ point₁ point₂ augmented
  letI : Algebra (Local.BaseRing c) (End T) := nativeActualGlobalEndBaseAlgebra
    (nativeActualContractionGammaHom (publishedIndependentCompletedContraction K c i hi)) T
  let e := nativeD5OriginalIndependentOldTwoTensorPublishedEnd81 K c i hi U T₁ T η₁ η₂ aff₁ aff₂ point₀ point₁ point₂ augmented
  let a := nativeD5OriginalIndependentFirstArcSurfaceAlgebra81 K c i hi U T₁ T η₁ η₂ aff₁ aff₂ point₀ point₁ point₂ augmented
  have hc' : (nativeD5PublishedOldToCompletedUnitOfItsOwnTwoTensors81 K c i hi U T₁ T η₁ η₂).IsCanonicalPullbackUnit :=
    sameUnit ▸ hc
  have read (x : End U) : e (both c x)=P.oldToCompleted.originalCanonicalEndRingHom81 hc x := by
    exact (nativeD5OriginalIndependentOldTwoTensorPublishedEnd_reads81 K c i hi U T₁ T η₁ η₂ aff₁ aff₂
      point₀ point₁ point₂ augmented x).trans
      ((nativeD5PublishedOldPointedEndEqualsItsOwnCompositeCanonicalMap81 K c i hi U T₁ T η₁ η₂ aff₁ aff₂
        point₀ point₁ point₂ augmented hc₁ hc₂ hc' x).trans
        (sameChosenCanonicalUnitEnd81 sameUnit hc hc' x).symm)
  exact P.originalActualStableSymbolsIdentifiedFromOwnTwoTensorEnd81 hc Kar D rfl a
    (nativeD5OriginalIndependentFirstArcDiskAction81 K c i hi U T₁ T η₁ η₂ aff₁ aff₂ point₀ point₁ point₂ augmented)
    e read result

#print axioms originalActualPublishedIdentifiedFromItsOwnOriginalTwoTensors81
end HigherReconstruction.D5ActualAffine
end
