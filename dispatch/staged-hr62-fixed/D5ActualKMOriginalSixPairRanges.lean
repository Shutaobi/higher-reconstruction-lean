import HROriginalKMSecondPivotCommon
import HROriginalKMFirstCommonPuLeg
import HROriginalKMSecondVAtlasPairs

/-! The three genuinely different first-leg coordinate reads for the
literal pair overlaps. A unit denominator on the sixth diagonal is
handled separately by the actual identity chart map. These retain
the original pivot-band and mixed u/v denominators. -/
noncomputable section

namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalSixPairRanges
open AlgebraicGeometry CategoryTheory
open W4Universal UniversalResidual HROriginalSecondPivotSpec HROriginalSecondPivotCommon
open OriginalRatioAmbient.HROriginalSecondPivotBands OriginalRatioAmbient.HROriginalSecondVAtlasPairs
open HROriginalSecondToFirst HROriginalFirstRefinement
universe u
variable (K : Type u) [Field K] [CharZero K]

theorem originalVPair_fst_range (r s : Fin 5) :
    Set.range (vAtlasF K r s).base =
      (↑(PrimeSpectrum.basicOpen (pivotSwitchDenominator K r (slotBand r s))) : Set (PrimeSpectrum (EAt K r))) :=
  PrimeSpectrum.localization_away_comap_range (SwitchedPivot K r (slotBand r s))
    (pivotSwitchDenominator K r (slotBand r s))

private def actualCommonPivotIso (r : Fin 5) :
    Spec (.of (OldVDenseU K)) ≅ Spec (.of (SixthPivotDoubleOpen K r)) where
  hom := Spec.map (sixthPivotToOldCommonEquiv K r).toCommRingCatIso.hom
  inv := Spec.map (sixthPivotToOldCommonEquiv K r).toCommRingCatIso.inv
  hom_inv_id := by rw [← Spec.map_comp, Iso.inv_hom_id, Spec.map_id]
  inv_hom_id := by rw [← Spec.map_comp, Iso.hom_inv_id, Spec.map_id]

private theorem actualCommonPivot_factor (r : Fin 5) :
    commonToPivot K r = (actualCommonPivotIso K r).hom ≫ universalSixthPivotOpenArrow K r := by
  simp only [commonToPivot, actualCommonPivotIso, universalSixthPivotOpenArrow, ← Spec.map_comp,
    CommRingCat.ofHom_comp]

theorem originalMixedToV_open (r : Fin 5) : IsOpenImmersion (commonToPivot K r) := by
  rw [actualCommonPivot_factor]
  letI := universalSixthPivotOpenArrow_isOpenImmersion K r
  infer_instance

theorem originalMixedToV_fst_range (r : Fin 5) :
    Set.range (commonToPivot K r).base =
      (↑(PrimeSpectrum.basicOpen (sixthPivotDenominator K r)) : Set (PrimeSpectrum (EAt K r))) := by
  have h := universalSixthPivotOpenArrow_range K r
  rw [← h, actualCommonPivot_factor]
  ext x
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨(actualCommonPivotIso K r).hom.base y, by simpa only [Scheme.comp_base_apply] using hy⟩
  · rintro ⟨y, hy⟩
    refine ⟨(actualCommonPivotIso K r).inv.base y, ?_⟩
    rw [Scheme.comp_base_apply, ← Scheme.comp_base_apply, Iso.inv_hom_id]
    exact hy

private def actualCommonSixthIso :
    Spec (.of (OldVDenseU K)) ≅ Spec (.of (OldUPrincipalV K)) where
  hom := Spec.map (exactReciprocalSixthCommonEquiv K).toCommRingCatIso.hom
  inv := Spec.map (exactReciprocalSixthCommonEquiv K).toCommRingCatIso.inv
  hom_inv_id := by rw [← Spec.map_comp, Iso.inv_hom_id, Spec.map_id]
  inv_hom_id := by rw [← Spec.map_comp, Iso.hom_inv_id, Spec.map_id]

private theorem actualCommonSixth_factor :
    oldVDenseUToPu K = (actualCommonSixthIso K).hom ≫ universalSixthCommonToSixth K := by
  simp only [oldVDenseUToPu, actualCommonSixthIso, universalSixthCommonToSixth, ← Spec.map_comp,
    CommRingCat.ofHom_comp] <;> rfl

theorem originalMixedToSixth_fst_range :
    Set.range (oldVDenseUToPu K).base =
      (↑(PrimeSpectrum.basicOpen (oldUBaseToPu K (oldUV K))) : Set (PrimeSpectrum (OldUPrincipal K))) := by
  have h := universalSixthCommonToSixth_range K
  rw [← h, actualCommonSixth_factor]
  ext x
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨(actualCommonSixthIso K).hom.base y, by simpa only [Scheme.comp_base_apply] using hy⟩
  · rintro ⟨y, hy⟩
    refine ⟨(actualCommonSixthIso K).inv.base y, ?_⟩
    rw [Scheme.comp_base_apply, ← Scheme.comp_base_apply, Iso.inv_hom_id]
    exact hy

#print axioms originalVPair_fst_range
#print axioms originalMixedToV_open
#print axioms originalMixedToV_fst_range
#print axioms originalMixedToSixth_fst_range
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalSixPairRanges
end
