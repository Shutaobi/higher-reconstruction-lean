import D5ActualPublishedCompletedMarkedDeleteFromNamedDuality
import HigherReconstruction.PaperJoins.Sec081OriginalSixKarQuiverMarksAndCompletedPhysicalKappaCorners
import HigherReconstruction.HBAtlas
import HigherReconstruction.GISymbols

/-! The actual Time.Atlas on the original published completed End,
with the original six Kar projectors, original pulled free summand,
and the exact known canonical deletion. The symbol reads are the
actual stable images of those same old marked generators. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine.NativeD5WholeCentralSameOriginalUnits
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry
open HigherReconstruction.D5Contact.Formal.Geometry.Affine
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HigherReconstruction.FiniteQuotient HigherReconstruction.FiniteQuotient.Standard
open HROriginalKMIndependentOldRawAtlas HROriginalPublishedCentralCut
open HROriginalPublishedIndependentCompleted HROriginalPublishedIndependentArc
open Moment.Transfer Moment.Transfer.Extending Moment.Transfer.GeometryMap
open scoped BigOperators
universe u
set_option autoImplicit false
set_option maxRecDepth 13000
set_option maxHeartbeats 2000000
variable {K : Type u} [Field K] [CharZero K] {c i : K} {hi : i^2=-1}
variable {U : (independentOldRawScheme K).Modules}
variable {U₀ : (independentOldZeroCartanScheme K).Modules}
variable {T : (publishedIndependentCompleted K c i hi).Modules}
variable {V₀ Vt : (publishedCompletedCentralSurface K c i hi).Modules}
variable (P : NativeD5WholeCentralSameOriginalUnits K c i hi
  (U:=U) (U₀:=U₀) (T:=T) (V₀:=V₀) (Vt:=Vt))
variable (hc : P.oldToCompleted.IsCanonicalPullbackUnit) (Kar : NativeActualOriginalKarMarkedChoice U)
variable (D : NativeD5PublishedCompletedExactTraceInputs K c i hi T)
local notation "R₀" => Local.BaseRing c
local notation "a" => nativeActualContractionGammaHom (publishedIndependentCompletedContraction K c i hi)

def originalActualPulledStructureInclusion81 :=
  P.oldToCompleted.pullOriginalFreeInclusion Kar.unit

def originalActualPulledStructureProjection81 :=
  P.oldToCompleted.pullOriginalFreeProjection hc Kar.projection

theorem originalActualPulledStructureSplit81 :
    P.originalActualPulledStructureInclusion81 Kar ≫ P.originalActualPulledStructureProjection81 hc Kar = 𝟙 _ :=
  P.oldToCompleted.pullOriginalFreeInclusion_projection hc Kar.unit Kar.projection Kar.isSplit

local notation "j₀" => P.originalActualPulledStructureInclusion81 Kar
local notation "p₀" => P.originalActualPulledStructureProjection81 hc Kar
local notation "sp" => P.originalActualPulledStructureSplit81 hc Kar
local notation "M₀" => NativeD5PublishedCompletedMarkedComplement K c i hi j₀ p₀ sp
local notation "qΓ" => nativeD5PublishedCompletedMarkedEndEquiv K c i hi j₀ p₀ sp
  (nativeD5PublishedCompletedEndPush_of_named_traceZero K c i hi j₀ p₀ sp D)

def originalActualPublishedCompletedTimeAtlas81 :
    letI := nativeActualGlobalEndBaseAlgebra a T
    letI := nativeD5PublishedCompletedComplementModule K c i hi j₀ p₀ sp
    Time.Atlas R₀ (End T) M₀ := by
  letI := nativeActualGlobalEndBaseAlgebra a T
  letI := nativeD5PublishedCompletedComplementModule K c i hi j₀ p₀ sp
  letI := nativeActualOldCartanEndAlgebra U
  let H := Kar.actualOrdinaryDiagram
  let f := P.oldToCompleted.originalCanonicalEndRingHom81 hc
  refine { u := qΓ
           v := P.originalSixKarMarkOnCompletedSheaf81 hc Kar
           ortho := ?_
           total := ?_
           free := ?_ }
  · intro j k
    change f (H.E j)*f (H.E k) = if j=k then f (H.E j) else 0
    rw [←map_mul,H.ortho]
    split <;> simp
  · change f (H.E none)+∑ j : Moment.V, f (H.E (some j))=1
    rw [←map_sum,←map_add]
    have full : H.E none+∑ j : Moment.V, H.E (some j)=1 := by
      simpa [Fin.sum_univ_succ,add_assoc] using H.one
    rw [full,map_one]
  · rw [P.originalSixKarMarkOnCompletedSheaf_free81 hc Kar]
    exact nativeD5PublishedCompletedMarkedEndEquiv_free K c i hi j₀ p₀ sp
      (nativeD5PublishedCompletedEndPush_of_named_traceZero K c i hi j₀ p₀ sp D)

def originalActualPublishedCompletedStableSymbols81 :
    letI := nativeD5PublishedCompletedComplementModule K c i hi j₀ p₀ sp
    Symbols (Stable R₀ M₀) := by
  letI := nativeActualGlobalEndBaseAlgebra a T
  letI := nativeD5PublishedCompletedComplementModule K c i hi j₀ p₀ sp
  letI := nativeActualOldCartanEndAlgebra U
  let B := P.originalActualPublishedCompletedTimeAtlas81 hc Kar D
  let H := Kar.actualOrdinaryDiagram
  exact ⟨fun j => Ideal.Quotient.mk (freeIdeal R₀ M₀) (B.mark j),
      fun e => Ideal.Quotient.mk (freeIdeal R₀ M₀)
        (clip (B.u (P.oldToCompleted.originalCanonicalEndRingHom81 hc (H.X e))))⟩

theorem originalActualPublishedCompletedStableSymbols_vertex81 (j : Moment.V) :
    letI := nativeActualGlobalEndBaseAlgebra a T
    letI := nativeD5PublishedCompletedComplementModule K c i hi j₀ p₀ sp
    (P.originalActualPublishedCompletedStableSymbols81 hc Kar D).vertex j =
      Ideal.Quotient.mk (freeIdeal R₀ M₀) ((P.originalActualPublishedCompletedTimeAtlas81 hc Kar D).mark j) := rfl

#print axioms originalActualPublishedCompletedTimeAtlas81
#print axioms originalActualPublishedCompletedStableSymbols_vertex81
end HigherReconstruction.D5ActualAffine.NativeD5WholeCentralSameOriginalUnits
end
