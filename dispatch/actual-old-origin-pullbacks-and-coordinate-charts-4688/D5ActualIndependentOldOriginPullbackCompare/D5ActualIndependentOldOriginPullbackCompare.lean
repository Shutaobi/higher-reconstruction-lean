import HROriginalKMNativeSpecPushout

/-! Use the same two base arrows when reindexing a literal ring pushout
and when comparing its resulting affine Scheme pullback. The second
identity is proved by the two projections, not by equality of objects. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
universe u v

theorem originalOrigin_reindex_pushout_left {A B C D E : Type u}
    [CommRing A] [CommRing B] [CommRing C] [CommRing D] [CommRing E]
    (e : E ≃+* B) (q : A →+* E) (l : A →+* B) (s : A →+* C) (f : B →+* D) (g : C →+* D)
    (h : IsPushout (CommRingCat.ofHom l) (CommRingCat.ofHom s) (CommRingCat.ofHom f) (CommRingCat.ofHom g))
    (hq : e.toRingHom.comp q = l) :
    IsPushout (CommRingCat.ofHom q) (CommRingCat.ofHom s)
      (CommRingCat.ofHom (f.comp e.toRingHom)) (CommRingCat.ofHom g) := by
  refine h.of_iso (Iso.refl _) e.symm.toCommRingCatIso (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · rw [Iso.refl_hom, Category.id_comp]
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    change e.symm (l x) = q x
    have hx : e (q x) = l x := DFunLike.congr_fun hq x
    rw [← hx, RingEquiv.symm_apply_apply]
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · rw [Iso.refl_hom, Category.comp_id]
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro y
    change f y = f (e (e.symm y))
    rw [RingEquiv.apply_symm_apply]
  · exact (Category.comp_id _).trans (Category.id_comp _).symm

section
variable {C : Type u} [Category.{v} C] {X X' U V B : C}
  {p : U ⟶ B} {q : V ⟶ B} {f : X ⟶ U} {g : X ⟶ V} {f' : X' ⟶ U} {g' : X' ⟶ V}

def originalOrigin_samePullbackIso (a : IsPullback f g p q) (b : IsPullback f' g' p q) : X ≅ X' where
  hom := b.lift f g a.w
  inv := a.lift f' g' b.w
  hom_inv_id := by
    apply a.hom_ext
    · rw [Category.assoc, a.lift_fst, b.lift_fst, Category.id_comp]
    · rw [Category.assoc, a.lift_snd, b.lift_snd, Category.id_comp]
  inv_hom_id := by
    apply b.hom_ext
    · rw [Category.assoc, b.lift_fst, a.lift_fst, Category.id_comp]
    · rw [Category.assoc, b.lift_snd, a.lift_snd, Category.id_comp]

theorem originalOrigin_samePullbackIso_fst (a : IsPullback f g p q) (b : IsPullback f' g' p q) :
    (originalOrigin_samePullbackIso a b).hom ≫ f' = f :=
  b.lift_fst _ _ _

theorem originalOrigin_samePullbackIso_snd (a : IsPullback f g p q) (b : IsPullback f' g' p q) :
    (originalOrigin_samePullbackIso a b).hom ≫ g' = g :=
  b.lift_snd _ _ _
end

#print axioms originalOrigin_reindex_pushout_left
#print axioms originalOrigin_samePullbackIso_fst
#print axioms originalOrigin_samePullbackIso_snd
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
