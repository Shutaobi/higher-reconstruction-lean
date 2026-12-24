import HigherReconstruction.PaperJoins.Sec081ActualPublishedOriginalTimeAtlasFromSameKarMarkDuality
import HigherReconstruction.D5GeoFreeColumn

/-! The actual complete six Kar projectors on the same original
complement, together with its verified completed McKay frame, exclude
even one free direct summand. This is stronger than the nonfreeness of
the whole module in GeometryMap.Result. The exact canonical Time.Atlas
already supplies both the total and the literal free-column mark. -/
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
set_option maxHeartbeats 1800000
attribute [local instance] HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.local_ring

variable {K : Type u} [Field K] [CharZero K] {c i : K} {hi : i^2=-1}
variable {U : (independentOldRawScheme K).Modules}
variable {U₀ : (independentOldZeroCartanScheme K).Modules}
variable {T : (publishedIndependentCompleted K c i hi).Modules}
variable {V₀ Vt : (publishedCompletedCentralSurface K c i hi).Modules}
variable (P : NativeD5WholeCentralSameOriginalUnits K c i hi
  (U:=U) (U₀:=U₀) (T:=T) (V₀:=V₀) (Vt:=Vt))
variable (hc : P.oldToCompleted.IsCanonicalPullbackUnit)
variable (Kar : NativeActualOriginalKarMarkedChoice U)
variable (D : NativeD5PublishedCompletedExactTraceInputs K c i hi T)

include D in
theorem originalActualPublishedMarkedComplementNoFree81
    (mckT : Restriction.McKay (P.originalSixKarMarkOnCompletedSheaf81 hc Kar)) :
    let j₀ := P.originalActualPulledStructureInclusion81 Kar
    let p₀ := P.originalActualPulledStructureProjection81 hc Kar
    let sp := P.originalActualPulledStructureSplit81 hc Kar
    let M₀ := NativeD5PublishedCompletedMarkedComplement K c i hi j₀ p₀ sp
    letI := nativeD5PublishedCompletedComplementModule K c i hi j₀ p₀ sp
    IsEmpty (Corner (Local.BaseRing c) M₀) := by
  intro j₀ p₀ sp M₀
  letI := nativeActualGlobalEndBaseAlgebra
    (nativeActualContractionGammaHom (publishedIndependentCompletedContraction K c i hi)) T
  letI := nativeD5PublishedCompletedComplementModule K c i hi j₀ p₀ sp
  let B := P.originalActualPublishedCompletedTimeAtlas81 hc Kar D
  have bas : Summands.Basic B.v := Restriction.basic_frame mckT
  have total : Restriction.completeFrame B.v := by
    simpa [Restriction.completeFrame, Fin.sum_univ_succ, add_assoc] using B.total
  exact Restriction.no_free_column bas total B.u.toRingEquiv B.free

#print axioms originalActualPublishedMarkedComplementNoFree81
end HigherReconstruction.D5ActualAffine.NativeD5WholeCentralSameOriginalUnits
end
