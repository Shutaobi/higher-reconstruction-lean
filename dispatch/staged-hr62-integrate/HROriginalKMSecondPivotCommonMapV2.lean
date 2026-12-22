import HROriginalKMSecondPivotSpec
import D5GeoKMUniversalSixthActualCommonSpecOpens

/-! Literal normalized v pivot principal open with its exact Spec factor and range, independent of the old-v affine base localization. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalSecondPivotCommon

open W4Universal UniversalResidual HROriginalSecondPivotSpec

universe u

noncomputable section

variable (K : Type u) [Field K] [CharZero K]

def commonToPivot (r : Fin 5) : Spec (.of (OldVDenseU K)) ⟶ Spec (.of (EAt K r)) :=
  Spec.map (CommRingCat.ofHom
    ((sixthPivotToOldCommonEquiv K r).toRingHom.comp (sixthPivotDoubleRead K r)))

private def commonPivotIso (r : Fin 5) :
    Spec (.of (OldVDenseU K)) ≅ Spec (.of (SixthPivotDoubleOpen K r)) where
  hom := Spec.map (sixthPivotToOldCommonEquiv K r).toCommRingCatIso.hom
  inv := Spec.map (sixthPivotToOldCommonEquiv K r).toCommRingCatIso.inv
  hom_inv_id := by rw [← Spec.map_comp, Iso.inv_hom_id, Spec.map_id]
  inv_hom_id := by rw [← Spec.map_comp, Iso.hom_inv_id, Spec.map_id]

private theorem commonFactor (r : Fin 5) :
    commonToPivot K r = (commonPivotIso K r).hom ≫ universalSixthPivotOpenArrow K r := by
  simp only [commonToPivot, commonPivotIso, universalSixthPivotOpenArrow, ← Spec.map_comp,
    CommRingCat.ofHom_comp]
  rfl

theorem commonToPivot_open (r : Fin 5) : IsOpenImmersion (commonToPivot K r) := by
  rw [commonFactor]
  letI := universalSixthPivotOpenArrow_isOpenImmersion K r
  infer_instance


theorem pivotCommon_range (r : Fin 5) :
    Set.range (commonToPivot K r).base =
      (↑(PrimeSpectrum.basicOpen (sixthPivotDenominator K r)) : Set (PrimeSpectrum (EAt K r))) := by
  have h := universalSixthPivotOpenArrow_range K r
  rw [← h, commonFactor]
  ext x
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨(commonPivotIso K r).hom.base y, by simpa only [Scheme.comp_base_apply] using hy⟩
  · rintro ⟨y, hy⟩
    have hinv : (commonPivotIso K r).hom.base ((commonPivotIso K r).inv.base y) = y := by
      simp only [← Scheme.comp_base_apply, Iso.inv_hom_id]
      rfl
    refine ⟨(commonPivotIso K r).inv.base y, ?_⟩
    rw [Scheme.comp_base_apply, hinv]
    exact hy

#print axioms commonToPivot_open
#print axioms pivotCommon_range

end

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalSecondPivotCommon
