import HigherReconstruction.DiagonalBRTVOriginalRouteHZeroEquiv31

/-! Ordinary Hom-surjectivity and equality after a functor are invariant
under an actual comparison natural iso across a category equivalence.
This result does not infer any functor or label comparison. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita
open CategoryTheory
universe u v w u' v' w'
variable {A : Type u} {C : Type v} {D : Type w}
  [CategoryTheory.Category.{u'} A] [CategoryTheory.Category.{v'} C]
  [CategoryTheory.Category.{w'} D]

theorem canonicalSigmaStableMapSurjAcrossIso31 (Q : A ⥤ C) (E : C ≌ D)
    (P : A ⥤ D) (η : Q ⋙ E.functor ≅ P) {X Y : A}
    (h : Function.Surjective (Q.map (X:=X) (Y:=Y))) :
    Function.Surjective (P.map (X:=X) (Y:=Y)) := by
  intro d
  obtain ⟨g,hg⟩ := E.functor.map_surjective
    ((η.app X).hom ≫ (d ≫ (η.app Y).inv))
  obtain ⟨f,hf⟩ := h g
  refine ⟨f,?_⟩
  have hnat : E.functor.map (Q.map f) ≫ (η.app Y).hom = (η.app X).hom ≫ P.map f :=
    η.hom.naturality f
  apply (cancel_epi (η.app X).hom).mp
  calc
    _ = E.functor.map (Q.map f) ≫ (η.app Y).hom := hnat.symm
    _ = ((η.app X).hom ≫ (d ≫ (η.app Y).inv)) ≫ (η.app Y).hom := by rw [hf,hg]
    _ = (η.app X).hom ≫ (d ≫ ((η.app Y).inv ≫ (η.app Y).hom)) := by
      simp only [CategoryTheory.Category.assoc]
    _ = _ := by rw [(η.app Y).inv_hom_id, CategoryTheory.Category.comp_id]

theorem canonicalSigmaStableMapEqAcrossIso31 (Q : A ⥤ C) (E : C ≌ D)
    (P : A ⥤ D) (η : Q ⋙ E.functor ≅ P) {X Y : A} (f g : X ⟶ Y) :
    P.map f = P.map g ↔ Q.map f = Q.map g := by
  have hf : E.functor.map (Q.map f) ≫ (η.app Y).hom = (η.app X).hom ≫ P.map f :=
    η.hom.naturality f
  have hg : E.functor.map (Q.map g) ≫ (η.app Y).hom = (η.app X).hom ≫ P.map g :=
    η.hom.naturality g
  constructor
  · intro h
    apply E.functor.map_injective
    apply (cancel_mono (η.app Y).hom).mp
    exact hf.trans ((congrArg (fun x => (η.app X).hom ≫ x) h).trans hg.symm)
  · intro h
    apply (cancel_epi (η.app X).hom).mp
    exact hf.symm.trans ((congrArg (fun x => E.functor.map x ≫ (η.app Y).hom) h).trans hg)

#print axioms canonicalSigmaStableMapSurjAcrossIso31
#print axioms canonicalSigmaStableMapEqAcrossIso31
end HigherReconstruction.PointRecovery.Morita
end
