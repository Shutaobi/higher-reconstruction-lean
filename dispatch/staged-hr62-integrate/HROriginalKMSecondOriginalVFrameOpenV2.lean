import HROriginalKMSecondOriginalVFrameTargetPullback

/-!
An actual arbitrary original v frame embeds openly in the native
five-pivot v atlas.  We prove the required global injectivity from
actual target preimages, then construct the open embedding and stalk
isomorphisms from the source cover using only the already pinned
locally-ringed-space open-immersion API.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient.HROriginalSecondOriginalVFrameOpen

open W4Universal UniversalResidual
open HROriginalSecondVAtlasPairs HROriginalSecondVAtlasGlue
open HROriginalSecondOriginalVFrameCover HROriginalSecondOriginalVFrameLanding
open HROriginalSecondOriginalVFrameIntoAtlas HROriginalSecondOriginalVFrameTargetPullback
universe u
variable (K : Type u) [Field K] [CharZero K]
variable (frame : Fin 4 → Bool)

attribute [local instance] originalVFramePatch_open originalVFramePatchLanding_open

theorem frameLanding_eval (i : Fin 5) (x : originalVFramePatch K frame i) :
    (originalVFramePatchLanding K frame i).base x =
      (originalVFrameIntoAtlas K frame).base ((originalVFramePatchIncl K frame i).base x) := by
  rw [← Scheme.comp_base_apply, originalVFrameIntoAtlas_on_patch]

theorem originalVFrameIntoAtlas_injective : Function.Injective (originalVFrameIntoAtlas K frame).base := by
  intro x y hxy
  obtain ⟨i, z, hz⟩ := vOriginalCover K ((originalVFrameIntoAtlas K frame).base x)
  have hPre (a : originalVFrameScheme K frame) (ha : (originalVFrameIntoAtlas K frame).base a =
      (originalVFrameIntoAtlas K frame).base x) : a ∈ Set.range (originalVFramePatchIncl K frame i).base := by
    rw [framePatch_range_preimage_of_named]
    exact ⟨z, hz.trans ha.symm⟩
  obtain ⟨p, hp⟩ := hPre x rfl
  obtain ⟨q, hq⟩ := hPre y hxy.symm
  have hpq : p = q := (originalVFramePatchLanding K frame i).isOpenEmbedding.injective (by
    rw [frameLanding_eval, frameLanding_eval, hp, hq]
    exact hxy)
  exact hp.symm.trans ((congrArg (fun t : originalVFramePatch K frame i =>
    (originalVFramePatchIncl K frame i).base t) hpq).trans hq)

theorem originalVFrameIntoAtlas_isOpenMap : IsOpenMap (originalVFrameIntoAtlas K frame).base := by
  intro U hU
  have hImage :
      (originalVFrameIntoAtlas K frame).base '' U = ⋃ i : Fin 5,
        (originalVFramePatchLanding K frame i).base ''
          ((originalVFramePatchIncl K frame i).base ⁻¹' U) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨i, z, hz⟩ := originalVFramePatch_covers K frame x
      apply Set.mem_iUnion.mpr
      refine ⟨i, z, ?_, ?_⟩
      · change (originalVFramePatchIncl K frame i).base z ∈ U
        rwa [hz]
      · rw [frameLanding_eval, hz]
    · intro hy
      obtain ⟨i, z, hz, he⟩ := Set.mem_iUnion.mp hy
      exact ⟨(originalVFramePatchIncl K frame i).base z, hz, (frameLanding_eval K frame i z).symm.trans he⟩
  rw [hImage]
  exact isOpen_iUnion (fun i =>
    (originalVFramePatchLanding K frame i).isOpenEmbedding.isOpenMap _ (hU.preimage (originalVFramePatchIncl K frame i).continuous))

theorem originalVFrameIntoAtlas_isOpenImmersion :
    IsOpenImmersion (originalVFrameIntoAtlas K frame) := by
  let f := originalVFrameIntoAtlas K frame
  have emb : Topology.IsOpenEmbedding f.base := Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
    f.continuous (originalVFrameIntoAtlas_injective K frame) (originalVFrameIntoAtlas_isOpenMap K frame)
  letI : ∀ x : originalVFrameScheme K frame, IsIso (f.toLRSHom.stalkMap x) := by
    intro x
    obtain ⟨i, y, hy⟩ := originalVFramePatch_covers K frame x
    let c := originalVFramePatchIncl K frame i
    have hc : c.base y = x := hy
    letI : IsOpenImmersion c := originalVFramePatch_open K frame i
    letI : IsOpenImmersion (c ≫ f) := by
      dsimp only [c, f]
      rw [originalVFrameIntoAtlas_on_patch]
      infer_instance
    rw [← hc]
    let g := f.toLRSHom.stalkMap (c.base y)
    let b := c.toLRSHom.stalkMap y
    letI : IsIso b := LocallyRingedSpace.IsOpenImmersion.stalk_iso c.toLRSHom y
    letI : IsIso (g ≫ b) := by
      have hcomp : g ≫ b = (c ≫ f).toLRSHom.stalkMap y :=
        (LocallyRingedSpace.stalkMap_comp c.toLRSHom f.toLRSHom y).symm
      rw [hcomp]
      exact LocallyRingedSpace.IsOpenImmersion.stalk_iso (c ≫ f).toLRSHom y
    have hInv : IsIso ((g ≫ b) ≫ inv b) := inferInstance
    simpa only [Category.assoc, IsIso.hom_inv_id, Category.comp_id] using hInv
  exact LocallyRingedSpace.IsOpenImmersion.of_stalk_iso f.toLRSHom emb

#print axioms originalVFrameIntoAtlas_injective
#print axioms originalVFrameIntoAtlas_isOpenMap
#print axioms originalVFrameIntoAtlas_isOpenImmersion

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient.HROriginalSecondOriginalVFrameOpen
