import HROriginalKMSecondOriginalVFramePairLanding

/-!
Every original standard-frame graph cut maps into the actual named
five-pivot v scheme by gluing its true principal open restrictions.
The map is over the exact old v-base, and its chart readbacks are the
actual native open landings. A global immersion or comparison of all
sixteen gluings is not asserted by this local-to-global map alone.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient.HROriginalSecondOriginalVFrameIntoAtlas

open W4Universal UniversalResidual
open HROriginalSecondOriginalVFrameCover HROriginalSecondOriginalVFrameUnion HROriginalSecondVAtlasGlue
open HROriginalSecondOriginalVFrameLanding HROriginalSecondOriginalVFramePairLanding
universe u
variable (K : Type u) [Field K] [CharZero K]
variable (frame : Fin 4 → Bool)

attribute [local instance] originalVFramePatch_open

theorem originalVFrameLanding_compatible (i j : Fin 5) :
    pullback.fst (originalVFramePatchIncl K frame i) (originalVFramePatchIncl K frame j) ≫
        originalVFramePatchLanding K frame i =
      pullback.snd (originalVFramePatchIncl K frame i) (originalVFramePatchIncl K frame j) ≫
        originalVFramePatchLanding K frame j := by
  let h := originalFramePatch_pair_pullback K frame i j
  rw [← cancel_epi h.isoPullback.hom]
  simp only [← Category.assoc, h.isoPullback_hom_fst, h.isoPullback_hom_snd]
  exact originalFramePairLanding_agrees K frame i j

def originalVFrameIntoAtlas : originalVFrameScheme K frame ⟶ vOriginalGlued K :=
  (originalVFrameCover K frame).glueMorphisms (originalVFramePatchLanding K frame)
    (originalVFrameLanding_compatible K frame)

theorem originalVFrameIntoAtlas_on_patch (i : Fin 5) :
    originalVFramePatchIncl K frame i ≫ originalVFrameIntoAtlas K frame = originalVFramePatchLanding K frame i :=
  (originalVFrameCover K frame).ι_glueMorphisms _ _ i

theorem originalVFrameIntoAtlas_over_old :
    originalVFrameIntoAtlas K frame ≫ vOriginalToOld K = originalVFrameToOld K frame := by
  apply (originalVFrameCover K frame).hom_ext
  intro i
  change originalVFramePatchIncl K frame i ≫ (originalVFrameIntoAtlas K frame ≫ vOriginalToOld K) =
    originalVFramePatchIncl K frame i ≫ originalVFrameToOld K frame
  rw [← Category.assoc, originalVFrameIntoAtlas_on_patch, originalVFramePatchLanding_reads_old]

#print axioms originalVFrameLanding_compatible
#print axioms originalVFrameIntoAtlas_on_patch
#print axioms originalVFrameIntoAtlas_over_old

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient.HROriginalSecondOriginalVFrameIntoAtlas
