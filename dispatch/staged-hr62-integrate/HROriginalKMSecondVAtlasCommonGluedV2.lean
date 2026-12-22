import HROriginalKMSecondSixthBandDense
import HROriginalKMSecondVAtlasGlue
import HROriginalKMSecondPivotCommon
import HROriginalKMCommonCoverLift

/-!
The same actual normalized v/sixth common open factors through every
chart of the genuine five-pivot v scheme. This common open in the
glued scheme is exactly the pullback of the old v principal open,
proved from the real native cover and its per-chart cartesian squares.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient.HROriginalSecondVAtlasCommonGlued

open W4Universal UniversalResidual UniversalSixth HROriginalSecondPivotCommon
open HROriginalSecondVAtlasPairs HROriginalSecondSixthBandDense HROriginalSecondVAtlasGlue
universe u
variable (K : Type u) [Field K] [CharZero K]

theorem oldCommonBand_to_namedPivot (i j : Fin 5) :
    oldCommonToBand K i j ≫ vAtlasF K i j = commonToPivot K i :=
  oldCommonToBand_reads_pivot K i j

private theorem commonToPivot_open' (i : Fin 5) : IsOpenImmersion (commonToPivot K i) := by
  let e := (sixthPivotToOldCommonEquiv K i).toCommRingCatIso
  have h : commonToPivot K i = Spec.map e.hom ≫ universalSixthPivotOpenArrow K i := by
    simp only [commonToPivot, e, universalSixthPivotOpenArrow, ← Spec.map_comp, CommRingCat.ofHom_comp]
  rw [h]
  letI := universalSixthPivotOpenArrow_isOpenImmersion K i
  infer_instance

private theorem commonToOldV_open' : IsOpenImmersion (commonToOldV K) := by
  letI : IsLocalization.Away (denomInOldV K) (OldVDenseU K) :=
    IsLocalization.Away.mul' (OldVDense K) (OldVDenseU K) (oldVProduct K) (originalOldVU K)
  exact IsOpenImmersion.of_isLocalization (S := OldVDenseU K) (denomInOldV K)

def oldCommonToVAtlas : Spec (.of (OldVDenseU K)) ⟶ vOriginalGlued K :=
  commonToPivot K 0 ≫ vOriginalIncl K 0

theorem oldCommonToVAtlas_open : IsOpenImmersion (oldCommonToVAtlas K) := by
  letI := commonToPivot_open' K 0
  letI := vOriginalIncl_open K 0
  unfold oldCommonToVAtlas
  infer_instance

theorem oldCommonToVAtlas_from_each (i : Fin 5) :
    commonToPivot K i ≫ vOriginalIncl K i = oldCommonToVAtlas K := by
  calc
    _ = oldCommonToBand K i 0 ≫ vAtlasF K i 0 ≫ vOriginalIncl K i := by
      rw [← Category.assoc, oldCommonBand_to_namedPivot]
    _ = oldCommonToBand K i 0 ≫ vAtlasT K i 0 ≫ vAtlasF K 0 i ≫ vOriginalIncl K 0 := by
      have h : vAtlasT K i 0 ≫ vAtlasF K 0 i ≫ vOriginalIncl K 0 =
          vAtlasF K i 0 ≫ vOriginalIncl K i := (vOriginalGlueData K).glue_condition (ULift.up i) (ULift.up (0 : Fin 5))
      rw [h]
    _ = _ := by
      rw [← Category.assoc, oldCommonToBand_reads_transition, ← Category.assoc, oldCommonBand_to_namedPivot]
      rfl

theorem oldCommonToVAtlas_is_pullback :
    IsPullback (oldCommonToVAtlas K) (𝟙 _) (vOriginalToOld K) (commonToOldV K) := by
  letI := commonToOldV_open' K
  letI := oldCommonToVAtlas_open K
  let cover := (vOriginalGlueData K).openCover
  refine Scheme.HROriginalKMCommonCoverLift.actual_common_pullback cover
    (vOriginalToOld K) (commonToOldV K) (oldCommonToVAtlas K) (ULift.up (0 : Fin 5))
    (fun i => commonToPivot K i.down) ?_ (fun i => oldCommonToVAtlas_from_each K i.down)
  intro i
  change IsPullback (commonToPivot K i.down) (𝟙 _)
    (vOriginalIncl K i.down ≫ vOriginalToOld K) (commonToOldV K)
  rw [vOriginalToOld_reads]
  exact pivotCommon_original_pullback K i.down

#print axioms oldCommonBand_to_namedPivot
#print axioms oldCommonToVAtlas_open
#print axioms oldCommonToVAtlas_from_each
#print axioms oldCommonToVAtlas_is_pullback

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient.HROriginalSecondVAtlasCommonGlued
