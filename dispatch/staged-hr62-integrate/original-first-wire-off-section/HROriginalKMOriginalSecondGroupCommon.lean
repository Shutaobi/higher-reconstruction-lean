import HROriginalKMSecondSixthGlue
import HROriginalKMPullbackTransportInv

/-! The same old V/Pu common, with its two independently read maps.
The pullback inside the full v atlas changes only the old V
presentation by the checked first-cut isomorphism. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalSecondGroupCommon

open HROriginalFirstWire HROriginalFirstRefinement HROriginalSecondToFirst HROriginalSecondPivotCommon
open OriginalRatioAmbient.HROriginalSecondVAtlasGlue OriginalRatioAmbient.HROriginalSecondVAtlasCommonGlued
open HROriginalKMPullbackTransportInv
universe u
variable (K : Type u) [Field K]

theorem originalOldGroup_common_pullback :
    IsPullback (oldVDenseUToVWire K) (oldVDenseUToPu K) (vIntoWire K) (puIntoWire K) := by
  refine pullback_transport_from_inverse (commonVPu_actual_intersection K).flip
    (oldVDenseUToOriginalCommon K) (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · simpa only [Iso.refl_hom, Category.comp_id] using oldVDenseUToOriginalCommon_reads_v K
  · simpa only [Iso.refl_hom, Category.comp_id] using oldVDenseUToOriginalCommon_reads_u K
  · simp only [Iso.refl_hom, Category.id_comp, Category.comp_id]
  · simp only [Iso.refl_hom, Category.id_comp, Category.comp_id]

variable [CharZero K]

def originalVGroupProjection : vOriginalGlued K ⟶ Spec (CommRingCat.of (FirstVProductCut K)) :=
  vOriginalToOld K ≫ (oldVCutIso K).hom

theorem originalVGroup_common_pullback :
    IsPullback (oldCommonToVAtlas K) (𝟙 _) (originalVGroupProjection K) (oldVDenseUToVWire K) := by
  refine pullback_transport_from_inverse (oldCommonToVAtlas_is_pullback K)
    (Iso.refl _) (Iso.refl _) (Iso.refl _) (oldVCutIso K).symm ?_ ?_ ?_ ?_
  · simp only [Iso.refl_hom, Category.id_comp, Category.comp_id]
  · simp only [Iso.refl_hom, Category.id_comp, Category.comp_id]
  · simp only [Iso.refl_hom, Category.id_comp, Iso.symm_hom, originalVGroupProjection,
      Category.assoc, Iso.hom_inv_id, Category.comp_id]
  · rw [← commonToOldV_reads_the_actual_v_cut K]
    simp only [Iso.refl_hom, Category.id_comp, Iso.symm_hom, Category.assoc, Iso.hom_inv_id, Category.comp_id]

#print axioms originalOldGroup_common_pullback
#print axioms originalVGroup_common_pullback

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalSecondGroupCommon
