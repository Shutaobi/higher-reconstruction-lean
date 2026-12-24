import HigherReconstruction.PaperJoins.Sec081ActualOriginalMatchesFromRealCompletedEndOldUniversal
import HigherReconstruction.PaperJoins.Sec081ActualPublishedOriginalTimeAtlasFromSameKarMarkDuality
import HigherReconstruction.GNResult
import HigherReconstruction.D5GeoMomentLift
import D5ActualPublishedEndAsNativeAlgEquiv

/-! The marked ordinary algebra for the very same original family,
using its actual canonical completed End, its actual structural
summand and exact qΓ, and the genuine old Cartan presentation. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine.NativeD5WholeCentralSameOriginalUnits
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry
open HigherReconstruction.D5Contact.Formal.Geometry.Affine
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMArcManuscriptCoordinates
open HigherReconstruction.D5Contact.Formal.GenericDoubleRoot HigherReconstruction.D5Contact.Formal.Singular
open HROriginalKMIndependentOldRawAtlas HROriginalSecondSixthGlue HROriginalFirstWire
open HROriginalKMSixArcGlued HROriginalKMSixArcToOld HROriginalKMSixArcContraction
open HROriginalKMSixCompletedGlued HROriginalKMSixCompletedToArc HROriginalKMSixCompletedContraction
open HROriginalKMOriginalCartanBase HROriginalKMArcGammaTarget
open HROriginalKMOriginalArcChartCompletedRings HROriginalKMActualOriginalCompletionFlat
open HROriginalPublishedIndependentCompleted HROriginalPublishedCentralCut
open Moment.Transfer Moment.Transfer.GeometryMap
open HigherReconstruction.FiniteQuotient HigherReconstruction.FiniteQuotient.Standard
open scoped TensorProduct
universe u
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 220000
attribute [local instance] HigherReconstruction.D5Contact.Formal.Geometry.Moment.Disk.Ordered.scalars
  HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.local_ring
  HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.noeth
variable {K : Type u} [Field K] [CharZero K] {c i : K} {hi : i^2=-1}
variable {U : (independentOldRawScheme K).Modules}
variable {U₀ : (independentOldZeroCartanScheme K).Modules}
variable {T : (publishedIndependentCompleted K c i hi).Modules}
variable {V₀ Vt : (publishedCompletedCentralSurface K c i hi).Modules}
variable (P : NativeD5WholeCentralSameOriginalUnits K c i hi
  (U:=U) (U₀:=U₀) (T:=T) (V₀:=V₀) (Vt:=Vt))
variable (hc : P.oldToCompleted.IsCanonicalPullbackUnit) (Kar : NativeActualOriginalKarMarkedChoice U)
variable (D : NativeD5PublishedCompletedExactTraceInputs K c i hi T)
local notation "R" => Local.BaseRing c
local notation "a" => nativeActualContractionGammaHom (publishedIndependentCompletedContraction K c i hi)
local notation "j₀" => P.originalActualPulledStructureInclusion81 Kar
local notation "p₀" => P.originalActualPulledStructureProjection81 hc Kar
local notation "sp" => P.originalActualPulledStructureSplit81 hc Kar
local notation "M₀" => NativeD5PublishedCompletedMarkedComplement K c i hi j₀ p₀ sp

-- The numerical finite/nonfree conditions are the first two fields of
-- Result for the same literal complement, not new geometric assumptions.
theorem originalActualStableSymbolsIdentifiedFromOwnTwoTensorEnd81
    [Algebra (Cartan K) (Base K)] (mark : algebraMap (Cartan K) (Base K)=Affine.parameter c)
    (aSurf : letI := nativeActualOldCartanEndAlgebra U
      Algebra (Surface c) (Base K⊗[Cartan K]End U))
    (act : letI := nativeActualOldCartanEndAlgebra U
      letI := aSurf
      DiskAction c (Base K⊗[Cartan K]End U))
    (e : letI := nativeActualOldCartanEndAlgebra U
      letI := aSurf
      letI := nativeActualGlobalEndBaseAlgebra a T
      GermTensor c (Specialized K (End U))≃ₐ[R]End T)
    (reads : letI := nativeActualOldCartanEndAlgebra U
      letI := aSurf
      ∀ x : End U,e (both c x)=P.oldToCompleted.originalCanonicalEndRingHom81 hc x)
    (result : letI := nativeD5PublishedCompletedComplementModule K c i hi j₀ p₀ sp
      Result c M₀) :
    letI := nativeActualGlobalEndBaseAlgebra a T
    letI := nativeD5PublishedCompletedComplementModule K c i hi j₀ p₀ sp
    letI := nativeD5PublishedCompletedComplementGround K c i hi j₀ p₀ sp
    letI := nativeD5PublishedCompletedComplementGround_tower K c i hi j₀ p₀ sp
    Identified (P.originalActualPublishedCompletedStableSymbols81 hc Kar D) := by
  letI := nativeActualOldCartanEndAlgebra U
  letI := aSurf
  letI := nativeActualGlobalEndBaseAlgebra a T
  letI := nativeD5PublishedCompletedComplementModule K c i hi j₀ p₀ sp
  letI := nativeD5PublishedCompletedComplementGround K c i hi j₀ p₀ sp
  letI := nativeD5PublishedCompletedComplementGround_tower K c i hi j₀ p₀ sp
  letI : Algebra R (End (nativeD5PublishedBundleAsNative K c i hi T)) :=
    nativeD5CompletedNativeEndAlgebra K c i hi T
  letI := D.finiteEnd
  let ψ := nativeD5PublishedEndAsNativeAlgEquiv K c i hi T
  letI : Module.Finite R (End T) := Module.Finite.of_surjective ψ.symm.toLinearMap ψ.symm.surjective
  letI : Module.Finite R (GermTensor c (Specialized K (End U))) :=
    Module.Finite.of_surjective e.symm.toLinearMap e.symm.surjective
  letI := result.1
  let B := P.originalActualPublishedCompletedTimeAtlas81 hc Kar D
  let H := Kar.actualOrdinaryDiagram
  let F := e.trans B.u
  have er (x : End U) : F (both c x)=B.u (P.oldToCompleted.originalCanonicalEndRingHom81 hc x) :=
    congrArg B.u (reads x)
  have free : F (both c (H.E none))=(C R M₀).e :=
    (er (H.E none)).trans B.free
  obtain ⟨φ,hφ⟩ := originalActualMatchesFromRealEndAndOldUniversal81 H Kar.actualOrdinaryDiagram_universal
    mark act F free result.2.1
  refine ⟨φ,?_,?_,hφ.2.2⟩
  · intro j
    have eq : (originalPhysicalStableSymbolsOfOldEnd81 H F).vertex j =
        (P.originalActualPublishedCompletedStableSymbols81 hc Kar D).vertex j := by
      change Ideal.Quotient.mk _ (clip (F (both c (H.E (some j))))) =
        Ideal.Quotient.mk _ (B.mark j)
      rw [er]
      rfl
    rw [←eq]
    exact hφ.1 j
  · intro a'
    have eq : (originalPhysicalStableSymbolsOfOldEnd81 H F).arrow a' =
        (P.originalActualPublishedCompletedStableSymbols81 hc Kar D).arrow a' := by
      change Ideal.Quotient.mk _ (clip (F (both c (H.X a')))) =
        Ideal.Quotient.mk _ (clip (B.u (P.oldToCompleted.originalCanonicalEndRingHom81 hc (H.X a'))))
      rw [er]
    rw [←eq]
    exact hφ.2.1 a'

#print axioms originalActualStableSymbolsIdentifiedFromOwnTwoTensorEnd81
end HigherReconstruction.D5ActualAffine.NativeD5WholeCentralSameOriginalUnits
end
