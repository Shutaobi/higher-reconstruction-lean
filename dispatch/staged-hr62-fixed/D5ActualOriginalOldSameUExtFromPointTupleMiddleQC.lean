import D5ActualOriginalOldSameUExtFromPointTupleSingletonMiddle
import D5ActualOriginalOldSameUExtReflectedMiddleFrame
import D5ActualOriginalOldTransportAnchorRefinement
import D5ActualChartFreeRetractSubopen
import D5ActualChartFreeRetractReindex
import D5ActualOriginalOldSameUUntransportedAffineQC
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.EquivFin

/-! Affine quasi-coherence and the finite presentation checks for
the very same old reflected extension. The sole geometric input
is the pointwise finite retract used already for its singleton
finite presentations. No coherent-derived category or placement
in a perverse heart is constructed here. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue HROriginalKMIndependentOldRawAtlas
universe u
variable (K : Type u) [Field K] [CharZero K] (U : (independentOldRawScheme K).Modules)
variable (localRetracts : ∀ x : independentOldRawScheme K,
  ∃ (L : (independentOldRawScheme K).Opens) (_ : x ∈ L) (n : ℕ),
    Nonempty (NativeActualMeetFiniteStructureRetract U L (Fin n)))

theorem nativeD5OriginalOldSameUExt_fromPointTuple_middlePointwise
    (c : NativeD5OriginalEndCechAllTupleSlots K (nativeD5OriginalOldSameUPointBundle K U) 1)
    (hc : nativeD5OriginalEndCechAllTupleDifferential K (nativeD5OriginalOldSameUPointBundle K U) 1 c = 0) :
    NativeActualTPointwiseSplit (nativeD5OriginalOldSameUExt_fromPointTuple K U c hc).middle
      (⊤ : (independentOldRawScheme K).Opens) := by
  classical
  let z := nativeD5OriginalCechAllTupleModuleToFiniteSlots K (nativeD5OriginalOldSameUPointEnd K U) 1 c
  let hz := nativeD5OriginalOldSameUEnd_pointTupleFiniteProjection_closed K U c hc
  let R := nativeD5OriginalOldSameUExtOrdinaryReflected K U z hz
  change NativeActualTPointwiseSplit R.middle (⊤ : (independentOldRawScheme K).Opens)
  have hU := nativeD5OriginalOldChosenPointwise_of_meetRetracts K U localRetracts
  intro x hx
  obtain ⟨A, _, hxA, n, ⟨P⟩⟩ := hU x hx
  obtain ⟨V, a, hV, hxW, sub⟩ := nativeD5OriginalOldTransportAnchorRefinement K x A hxA
  let W := nativeD5OriginalOldOpenOfNative K V
  let P' := P.onSubopen sub
  obtain ⟨F, _⟩ := nativeD5OriginalOldSameUExtReflected_middleFrame K U z hz V a hV P'
  let J := Fin n ⊕ Fin n
  let e : Fin (Fintype.card J) ≃ J := (Fintype.equivFin J).symm
  exact ⟨W, le_top, hxW, Fintype.card J, ⟨nativeActualChartFreeRetractReindex F e⟩⟩

theorem nativeD5OriginalOldSameUExt_fromPointTuple_affineCoherenceChecks
    (c : NativeD5OriginalEndCechAllTupleSlots K (nativeD5OriginalOldSameUPointBundle K U) 1)
    (hc : nativeD5OriginalEndCechAllTupleDifferential K (nativeD5OriginalOldSameUPointBundle K U) 1 c = 0) :
    let Y := independentOldRawScheme K
    let R := nativeD5OriginalOldSameUExt_fromPointTuple K U c hc
    nativeActualAffineQC Y U ∧ nativeActualAffineQC Y R.middle ∧
      (∀ x : Y, ∃ a : Fin 6,
        x ∈ nativeD5OriginalOldOpenOfNative K (nativeD5OriginalSixOrderedAtlas K a)) ∧
      ∀ a : Fin 6,
        let W := nativeD5OriginalOldOpenOfNative K (nativeD5OriginalSixOrderedAtlas K a)
        Nonempty (NativeActualSpecOpenPresentation W) ∧
          Module.FinitePresentation (chartRing W) (chartSections W U) ∧
          Module.FinitePresentation (chartRing W) (chartSections W R.middle) := by
  dsimp only
  refine ⟨nativeD5OriginalOldSameU_untransported_affineQC K U localRetracts,
    nativeActualAffineQC_of_pointwiseSplit
      (nativeD5OriginalOldSameUExt_fromPointTuple_middlePointwise K U localRetracts c hc),
    nativeD5OriginalOldTransportAnchorCover K, ?_⟩
  intro a
  let P := nativeD5OriginalOldSelfExtensionSingletonSpec K a
  exact ⟨⟨P⟩, nativeD5OriginalOldSameUWindow_finitePresentation K U localRetracts P,
    nativeD5OriginalOldSameUExt_fromPointTuple_singletonMiddleFinitePresentation K U localRetracts c hc a⟩

#print axioms nativeD5OriginalOldSameUExt_fromPointTuple_middlePointwise
#print axioms nativeD5OriginalOldSameUExt_fromPointTuple_affineCoherenceChecks
end HigherReconstruction.D5ActualAffine
end
