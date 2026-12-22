import HROriginalKMOriginalVFrameCommonNative
import HROriginalKMSecondOriginalVFrameIntoAtlas
import HROriginalKMSecondVAtlasCommonGlued

/-!
The principal old-base common open of every original v frame lands in
the **same** common open of the true five-chart v scheme, with both
actual arrows agreeing.  Pullback right cancellation uses the scheme
square already proved over the old v chart, not a density argument.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMOriginalVFrameCommonAtlas

open W4Universal UniversalResidual
open HROriginalSecondPivotCommon HROriginalKMOriginalVFrameCommonNative
open OriginalRatioAmbient.HROriginalSecondOriginalVFrameCover
open OriginalRatioAmbient.HROriginalSecondOriginalVFrameLanding
open OriginalRatioAmbient.HROriginalSecondOriginalVFrameIntoAtlas
open OriginalRatioAmbient.HROriginalSecondVAtlasGlue OriginalRatioAmbient.HROriginalSecondVAtlasCommonGlued
universe u
variable (K : Type u) [Field K] [CharZero K]
variable (frame : Fin 4 → Bool)

theorem frameCommon_reads_same_atlas_arrow :
    frameCommonFromOldVDenseU K frame ≫ originalVFrameIntoAtlas K frame = oldCommonToVAtlas K := by
  let h := oldCommonToVAtlas_is_pullback K
  let n := frameCommonFromOldVDenseU K frame ≫ originalVFrameIntoAtlas K frame
  have compat : n ≫ vOriginalToOld K = (𝟙 _) ≫ commonToOldV K := by
    change (frameCommonFromOldVDenseU K frame ≫ originalVFrameIntoAtlas K frame) ≫ vOriginalToOld K = (𝟙 _) ≫ commonToOldV K
    rw [Category.assoc, originalVFrameIntoAtlas_over_old, Category.id_comp]
    exact frameCommonFromOldVDenseU_over_old K frame
  let l := h.lift n (𝟙 _) compat
  have hl : l = 𝟙 _ := by
    simpa only [l, Category.comp_id] using h.lift_snd n (𝟙 _) compat
  calc
    n = l ≫ oldCommonToVAtlas K := (h.lift_fst n (𝟙 _) compat).symm
    _ = oldCommonToVAtlas K := by rw [hl, Category.id_comp]

theorem frameCommon_same_atlas_pullback :
    IsPullback (frameCommonFromOldVDenseU K frame) (𝟙 _)
      (originalVFrameIntoAtlas K frame) (oldCommonToVAtlas K) := by
  have hOut : IsPullback (frameCommonFromOldVDenseU K frame)
      ((𝟙 _) ≫ (𝟙 _)) (originalVFrameIntoAtlas K frame ≫ vOriginalToOld K) (commonToOldV K) := by
    rw [Category.id_comp, originalVFrameIntoAtlas_over_old]
    exact frameCommonFromOldVDenseU_pullback K frame
  exact IsPullback.of_bot hOut
    ((frameCommon_reads_same_atlas_arrow K frame).trans (Category.id_comp _).symm)
    (oldCommonToVAtlas_is_pullback K)

#print axioms frameCommon_reads_same_atlas_arrow
#print axioms frameCommon_same_atlas_pullback

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMOriginalVFrameCommonAtlas
