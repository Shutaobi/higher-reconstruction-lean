import Mathlib.CategoryTheory.Whiskering
import Mathlib.CategoryTheory.EqToHom

/-! A natural isomorphism descends over a functor which is onto on
the indicated actual objects and surjective on their Hom sets. The
transport is explicitly along the chosen true object equalities. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita
open CategoryTheory
universe a b c x y z
variable {C : Type a} {D : Type b} {E : Type c}
variable [CategoryTheory.Category.{x} C] [CategoryTheory.Category.{y} D] [CategoryTheory.Category.{z} E]

def fullObjectSectionDescentNatIso31 (P : C ⥤ D) (s : D → C)
    (hs : ∀ X, P.obj (s X) = X)
    (hf : ∀ X Y, Function.Surjective
      (P.map : (X ⟶ Y) → (P.obj X ⟶ P.obj Y)))
    (G H : D ⥤ E) (e : P ⋙ G ≅ P ⋙ H) : G ≅ H := by
  let j (X : D) : X ≅ P.obj (s X) := eqToIso (hs X).symm
  refine NatIso.ofComponents (fun X => G.mapIso (j X) ≪≫ e.app (s X) ≪≫ H.mapIso (j X).symm) ?_
  intro X Y f
  obtain ⟨g,hg⟩ := hf (s X) (s Y) ((j X).inv ≫ f ≫ (j Y).hom)
  let ex := (e.app (s X)).hom
  let ey := (e.app (s Y)).hom
  have hG : G.map f ≫ G.map (j Y).hom = G.map (j X).hom ≫ G.map (P.map g) := by
    rw [← G.map_comp,← G.map_comp,hg]
    simp only [Iso.hom_inv_id_assoc]
  have hH : H.map (P.map g) ≫ H.map (j Y).inv = H.map (j X).inv ≫ H.map f := by
    rw [← H.map_comp,← H.map_comp,hg]
    simp only [Category.assoc,Iso.hom_inv_id,Category.comp_id]
  have hn : G.map (P.map g) ≫ ey = ex ≫ H.map (P.map g) := e.hom.naturality g
  change G.map f ≫ (G.map (j Y).hom ≫ ey ≫ H.map (j Y).inv) =
    (G.map (j X).hom ≫ ex ≫ H.map (j X).inv) ≫ H.map f
  calc
    _ = (G.map f ≫ G.map (j Y).hom) ≫ (ey ≫ H.map (j Y).inv) := (Category.assoc _ _ _).symm
    _ = (G.map (j X).hom ≫ G.map (P.map g)) ≫ (ey ≫ H.map (j Y).inv) :=
      congrArg (fun k => k ≫ (ey ≫ H.map (j Y).inv)) hG
    _ = G.map (j X).hom ≫ (G.map (P.map g) ≫ ey) ≫ H.map (j Y).inv := by simp only [Category.assoc]
    _ = G.map (j X).hom ≫ (ex ≫ H.map (P.map g)) ≫ H.map (j Y).inv :=
      congrArg (fun k => G.map (j X).hom ≫ k ≫ H.map (j Y).inv) hn
    _ = G.map (j X).hom ≫ ex ≫ (H.map (P.map g) ≫ H.map (j Y).inv) := by simp only [Category.assoc]
    _ = G.map (j X).hom ≫ ex ≫ (H.map (j X).inv ≫ H.map f) :=
      congrArg (fun k => G.map (j X).hom ≫ ex ≫ k) hH
    _ = _ := by simp only [Category.assoc]

#print axioms fullObjectSectionDescentNatIso31
end HigherReconstruction.PointRecovery.Morita
end
