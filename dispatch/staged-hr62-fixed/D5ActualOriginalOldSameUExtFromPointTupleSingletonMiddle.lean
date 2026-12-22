import D5ActualOriginalOldSameUExtFromPointTupleKernelCokernel
import D5ActualOriginalOldSameUExtSingletonMiddleFinitePresentation

/-! Finite presentation of the very same reflected middle on each
actual old affine singleton. The only new input at this step is
the existing pointwise finite retract of the same old U. Neither
a coherent derived realization nor a global split is assumed. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue HROriginalKMIndependentOldRawAtlas
universe u
variable (K : Type u) [Field K] [CharZero K] (U : (independentOldRawScheme K).Modules)

theorem nativeD5OriginalOldSameUExt_fromPointTuple_singletonMiddleFinitePresentation
    (localRetracts : ∀ x : independentOldRawScheme K,
      ∃ (L : (independentOldRawScheme K).Opens) (_ : x ∈ L) (n : ℕ),
        Nonempty (NativeActualMeetFiniteStructureRetract U L (Fin n)))
    (c : NativeD5OriginalEndCechAllTupleSlots K (nativeD5OriginalOldSameUPointBundle K U) 1)
    (hc : nativeD5OriginalEndCechAllTupleDifferential K (nativeD5OriginalOldSameUPointBundle K U) 1 c = 0)
    (a : Fin 6) :
    let W := nativeD5OriginalOldOpenOfNative K (nativeD5OriginalSixOrderedAtlas K a)
    Module.FinitePresentation (chartRing W)
      (chartSections W (nativeD5OriginalOldSameUExt_fromPointTuple K U c hc).middle) :=
  nativeD5OriginalOldSameUExtReflected_singletonMiddleFinitePresentation K U localRetracts
    (nativeD5OriginalCechAllTupleModuleToFiniteSlots K (nativeD5OriginalOldSameUPointEnd K U) 1 c)
    (nativeD5OriginalOldSameUEnd_pointTupleFiniteProjection_closed K U c hc) a

#print axioms nativeD5OriginalOldSameUExt_fromPointTuple_singletonMiddleFinitePresentation
end HigherReconstruction.D5ActualAffine
end
