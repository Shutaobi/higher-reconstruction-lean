import D5GeoKMOriginalResidualCanonicalPivotTransition

/-!
The literal original minimal pair transition preserves the common dense
graph embedding. The source and target of the equality are the entire
specified affine overlap. Density is used later via injectivity, not to
replace a Scheme equality by an equality only of closed points.
-/

noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient.HROriginalSecondPivotMinDense

open W4Universal UniversalResidual
universe u
variable (K : Type u) [Field K] [CharZero K]
variable (r s : Fin 5) (hrs : r ≤ s)

theorem originalMinTransition_on_ambient (a : AmbientOverlap K (changingSlots r s)) :
    originalSwitchedPivotTransition K r s hrs
      (localizedAmbientPivotRead K r (changingSlots r s) a) =
    localizedAmbientPivotRead K s (changingSlots r s)
      (ambientProjectiveSwitch K (changingSlots r s) a) := by
  let J := changingSlots r s
  rw [← actualOverlapQuotReadEquiv_mk K r J a]
  change actualOverlapQuotReadEquiv K s J
    (graphOverlapForward K r s hrs
      ((actualOverlapQuotReadEquiv K r J).symm
        (actualOverlapQuotReadEquiv K r J
          (Ideal.Quotient.mk (leftGraphIdeal K r s) a)))) =
    localizedAmbientPivotRead K s J (ambientProjectiveSwitch K J a)
  rw [RingEquiv.symm_apply_apply, graphOverlapForward_mk]
  exact actualOverlapQuotReadEquiv_mk K s J (ambientProjectiveSwitch K J a)

theorem originalMinTransition_dense (z : SwitchedPivot K r (changingSlots r s)) :
    localizedResidualSigma K s (changingSlots r s)
      (originalSwitchedPivotTransition K r s hrs z) =
    localizedResidualSigma K r (changingSlots r s) z := by
  let J := changingSlots r s
  obtain ⟨a, ha⟩ := localizedAmbientPivotRead_surj K r J z
  rw [← ha, originalMinTransition_on_ambient]
  have h := DFunLike.congr_fun (original_graph_ambient_transition K r s hrs) a
  simpa only [localizedGraphGamma_factor_pivot, RingHom.comp_apply] using h

#print axioms originalMinTransition_on_ambient
#print axioms originalMinTransition_dense

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient.HROriginalSecondPivotMinDense
