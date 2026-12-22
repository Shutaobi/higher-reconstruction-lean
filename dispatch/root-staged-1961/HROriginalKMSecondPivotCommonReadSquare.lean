import HROriginalKMSecondPivotCommonBase
import HROriginalKMSecondPivotCommonMap
import HROriginalKMSecondSixthBandDense

/-! The literal PV U denominator and exact restriction over the same old v affine scheme, sealing the native preimage range. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalSecondPivotCommon

open W4Universal UniversalResidual HROriginalSecondPivotSpec

universe u

noncomputable section

variable (K : Type u) [Field K] [CharZero K]

omit [CharZero K] in
theorem pivotDenominator_is_actual_base_read (r : Fin 5) :
    oldToResidual K r (denomInOldV K) = sixthPivotDenominator K r := by
  unfold denomInOldV oldVProduct originalOldVU sixthPivotDenominator sixthPivotNativeU
  rw [map_mul, oldToResidual_C, oldToResidual_C]

theorem pivotCommon_reads_original_v (r : Fin 5) :
    commonToPivot K r ≫ pivotToV K r = commonToOldV K := by
  have h : ((sixthPivotToOldCommonEquiv K r).toRingHom.comp (sixthPivotDoubleRead K r)).comp
      (oldToResidual K r) = (exactOldVDenseURead K).comp (oldVOpen K) := by
    apply RingHom.ext
    intro a
    change sixthPivotToOldCommonEquiv K r
      (sixthPivotDoubleRead K r (oldToResidual K r a)) = exactOldVDenseURead K (oldVOpen K a)
    rw [OriginalRatioAmbient.HROriginalSecondSixthBandDense.actualSixthPivotDenseRead]
    exact congrArg (exactOldVDenseURead K) (DFunLike.congr_fun (oldV_all_residual_comp K r) a)
  simp only [commonToPivot, pivotToV, commonToOldV, ← Spec.map_comp, ← CommRingCat.ofHom_comp, h]


theorem pivotCommon_is_actual_preimage (r : Fin 5) :
    Set.range (commonToPivot K r).base =
      (pivotToV K r).base ⁻¹' Set.range (commonToOldV K).base := by
  rw [pivotCommon_range, oldCommon_range]
  ext x
  change sixthPivotDenominator K r ∉ x.asIdeal ↔ oldToResidual K r (denomInOldV K) ∉ x.asIdeal
  rw [pivotDenominator_is_actual_base_read]

#print axioms pivotDenominator_is_actual_base_read
#print axioms pivotCommon_reads_original_v
#print axioms pivotCommon_is_actual_preimage

end

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalSecondPivotCommon
