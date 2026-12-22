import D5GeoKMOriginalResidualCanonicalPivotTransition

/-! Original projective switches commute with the same old dense
graph, on the already-constructed genuine affine overlaps. In
every literal changed slot, the product of the transported
left affine coordinate with the right affine coordinate is 1. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient
open W4Universal UniversalResidual
universe u
variable (K : Type u) [Field K] [CharZero K]
variable (r s : Fin 5) (hrs : r ≤ s)

theorem originalSwitchedPivotTransition_ambient_read
    (a : AmbientOverlap K (changingSlots r s)) :
    originalSwitchedPivotTransition K r s hrs
      (localizedAmbientPivotRead K r (changingSlots r s) a) =
      localizedAmbientPivotRead K s (changingSlots r s)
        (ambientProjectiveSwitch K (changingSlots r s) a) := by
  change actualOverlapQuotReadEquiv K s (changingSlots r s)
      (graphOverlapForward K r s hrs
        ((actualOverlapQuotReadEquiv K r (changingSlots r s)).symm
          (localizedAmbientPivotRead K r (changingSlots r s) a))) = _
  rw [← actualOverlapQuotReadEquiv_mk K r (changingSlots r s) a, RingEquiv.symm_apply_apply,
    graphOverlapForward_mk, actualOverlapQuotReadEquiv_mk]

theorem originalSwitchedPivotTransition_factors_same_dense (a : SwitchedPivot K r (changingSlots r s)) :
    localizedResidualSigma K s (changingSlots r s) (originalSwitchedPivotTransition K r s hrs a) =
      localizedResidualSigma K r (changingSlots r s) a := by
  obtain ⟨z, rfl⟩ := localizedAmbientPivotRead_surj K r (changingSlots r s) a
  rw [originalSwitchedPivotTransition_ambient_read]
  calc
    _ = localizedGraphGamma K s (changingSlots r s)
        (ambientProjectiveSwitch K (changingSlots r s) z) :=
      (RingHom.congr_fun (localizedGraphGamma_factor_pivot K s (changingSlots r s)) _).symm
    _ = localizedGraphGamma K r (changingSlots r s) z :=
      RingHom.congr_fun (original_graph_ambient_transition K r s hrs) z
    _ = _ := RingHom.congr_fun (localizedGraphGamma_factor_pivot K r (changingSlots r s)) z

theorem originalSwitchedPivotTransition_reciprocal_slot (j : Fin 4) (hj : j ∈ changingSlots r s) :
    originalSwitchedPivotTransition K r s hrs
        (openSwitchedPivot K r (changingSlots r s) (projectiveValueAt K r j)) *
      openSwitchedPivot K s (changingSlots r s) (projectiveValueAt K s j) = 1 := by
  apply localizedResidualSigma_injective K s (changingSlots r s)
  rw [map_mul, map_one, originalSwitchedPivotTransition_factors_same_dense,
    localizedResidualSigma_read, localizedResidualSigma_read, residualDenseSigma_oldRatio,
    residualDenseSigma_oldRatio]
  exact original_graph_flip_read K r s j hj

#print axioms originalSwitchedPivotTransition_ambient_read
#print axioms originalSwitchedPivotTransition_factors_same_dense
#print axioms originalSwitchedPivotTransition_reciprocal_slot
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient
end
