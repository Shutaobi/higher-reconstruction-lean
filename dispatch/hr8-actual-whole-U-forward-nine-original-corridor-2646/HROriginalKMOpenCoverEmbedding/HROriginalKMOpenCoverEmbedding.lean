import HROriginalKMRelativeOpenCoverRanges
import Mathlib.AlgebraicGeometry.Gluing

/-! A map obtained on a real open cover is an open immersion if
each actual piece embeds openly and the native overlaps in the
target are exactly those in the source. This uses actual
injectivity, openness and stalk maps, not topological agreement only. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMOpenCoverEmbedding

open HROriginalKMRelativeOpenCoverRanges
universe u v
variable {X Y : Scheme.{u}} (C : Scheme.OpenCover.{v} X) (f : X ⟶ Y)
variable (j : ∀ a, C.X a ⟶ Y) (hj : ∀ a, C.f a ≫ f = j a)
variable (ho : ∀ a, IsOpenImmersion (j a))
variable (hp : ∀ a b,
  IsPullback (pullback.fst (C.f a) (C.f b)) (pullback.snd (C.f a) (C.f b)) (j a) (j b))

include hj in
private theorem piece_eval (a : C.I₀) (z : C.X a) : (j a).base z = f.base ((C.f a).base z) := by
  rw [← Scheme.comp_base_apply, hj]

include hj ho hp in
theorem injective_of_open_cover_overlaps : Function.Injective f.base := by
  intro x y hxy
  obtain ⟨a, u, hu⟩ := C.exists_eq x
  obtain ⟨b, v, hv⟩ := C.exists_eq y
  have h : (j a).base u = (j b).base v := by
    rw [piece_eval C f j hj, piece_eval C f j hj, hu, hv]
    exact hxy
  letI := ho b
  have hx : u ∈ Set.range (pullback.fst (C.f a) (C.f b)).base := by
    rw [range_real_left_pullback (hp a b)]
    exact ⟨v, h.symm⟩
  obtain ⟨z, hz⟩ := hx
  have hz₁ : (j a).base ((pullback.fst (C.f a) (C.f b)).base z) =
      (j b).base ((pullback.snd (C.f a) (C.f b)).base z) := by
    rw [← Scheme.comp_base_apply, ← Scheme.comp_base_apply, (hp a b).w]
  have hz₂ : (pullback.snd (C.f a) (C.f b)).base z = v :=
    (j b).isOpenEmbedding.injective (by rw [hz, h] at hz₁; exact hz₁.symm)
  have hw : (C.f a).base ((pullback.fst (C.f a) (C.f b)).base z) =
      (C.f b).base ((pullback.snd (C.f a) (C.f b)).base z) := by
    rw [← Scheme.comp_base_apply, ← Scheme.comp_base_apply, pullback.condition]
  rw [hz, hz₂, hu, hv] at hw
  exact hw

include hj ho in
theorem isOpenMap_of_open_cover_pieces : IsOpenMap f.base := by
  intro U hU
  have hImage : f.base '' U = ⋃ a : C.I₀, (j a).base '' ((C.f a).base ⁻¹' U) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨a, z, hz⟩ := C.exists_eq x
      apply Set.mem_iUnion.mpr
      refine ⟨a, z, ?_, ?_⟩
      · change (C.f a).base z ∈ U
        rwa [hz]
      · rw [piece_eval C f j hj, hz]
    · intro hy
      obtain ⟨a, z, hz, he⟩ := Set.mem_iUnion.mp hy
      exact ⟨(C.f a).base z, hz, (piece_eval C f j hj a z).symm.trans he⟩
  rw [hImage]
  exact isOpen_iUnion (fun a => by
    letI := ho a
    exact (j a).isOpenEmbedding.isOpenMap _ (hU.preimage (C.f a).continuous))

include hj ho hp in
theorem openImmersion_of_open_cover_overlaps : IsOpenImmersion f := by
  have emb : Topology.IsOpenEmbedding f.base := Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
    f.continuous (injective_of_open_cover_overlaps C f j hj ho hp) (isOpenMap_of_open_cover_pieces C f j hj ho)
  letI : ∀ x : X, IsIso (f.toLRSHom.stalkMap x) := by
    intro x
    obtain ⟨a, y, hy⟩ := C.exists_eq x
    let c := C.f a
    have hc : c.base y = x := hy
    letI : IsOpenImmersion c := inferInstanceAs (IsOpenImmersion (C.f a))
    letI : IsOpenImmersion (c ≫ f) := by
      dsimp only [c]
      rw [hj]
      exact ho a
    rw [← hc]
    let g := f.toLRSHom.stalkMap (c.base y)
    let b := c.toLRSHom.stalkMap y
    letI : IsIso b := LocallyRingedSpace.IsOpenImmersion.stalk_iso c.toLRSHom y
    letI : IsIso (g ≫ b) := by
      have hcomp : g ≫ b = (c ≫ f).toLRSHom.stalkMap y :=
        (LocallyRingedSpace.stalkMap_comp c.toLRSHom f.toLRSHom y).symm
      rw [hcomp]
      exact LocallyRingedSpace.IsOpenImmersion.stalk_iso (c ≫ f).toLRSHom y
    have hinv : IsIso ((g ≫ b) ≫ inv b) := inferInstance
    simpa only [Category.assoc, IsIso.hom_inv_id, Category.comp_id] using hinv
  exact LocallyRingedSpace.IsOpenImmersion.of_stalk_iso f.toLRSHom emb

#print axioms injective_of_open_cover_overlaps
#print axioms isOpenMap_of_open_cover_pieces
#print axioms openImmersion_of_open_cover_overlaps

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMOpenCoverEmbedding
