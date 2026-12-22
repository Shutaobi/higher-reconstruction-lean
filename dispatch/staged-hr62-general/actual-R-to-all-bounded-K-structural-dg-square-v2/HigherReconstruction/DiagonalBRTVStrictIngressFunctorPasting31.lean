import Mathlib.CategoryTheory.Whiskering

/-! Ordinary pasting after two independent true dg square readbacks.
Nothing about the homological or Verdier hypotheses is added here. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.TableHomLift31
open CategoryTheory
universe a b c d e f z
variable {A : Type a} {B : Type b} {C : Type c} {D : Type d}
  {E : Type e} {F : Type f} {Z : Type z}
variable [Category A] [Category B] [Category C] [Category D] [Category E] [Category F] [Category Z]

def strictIngressLiftedPasting31
    (pC : A ⥤ B) (u : B ⥤ C) (j : C ⥤ D) (g : D ⥤ Z)
    (r : C ⥤ F) (k : F ⥤ Z) (i : A ⥤ E) (p : E ⥤ F)
    (h : j ⋙ g ≅ r ⋙ k) (e : pC ⋙ (u ⋙ r) ≅ i ⋙ p) :
    pC ⋙ ((u ⋙ j) ⋙ g) ≅ i ⋙ (p ⋙ k) :=
  Functor.isoWhiskerLeft pC (Functor.associator u j g) ≪≫
    Functor.isoWhiskerLeft pC (Functor.isoWhiskerLeft u h) ≪≫
    Functor.isoWhiskerLeft pC (Functor.associator u r k).symm ≪≫
    (Functor.associator pC (u ⋙ r) k).symm ≪≫
    Functor.isoWhiskerRight e k ≪≫ Functor.associator i p k

def strictIngressRawPasting31
    (pC : A ⥤ C) (j : C ⥤ D) (g : D ⥤ Z)
    (r : C ⥤ F) (k : F ⥤ Z) (i : A ⥤ E) (p : E ⥤ F)
    (h : j ⋙ g ≅ r ⋙ k) (e : pC ⋙ r ≅ i ⋙ p) :
    pC ⋙ (j ⋙ g) ≅ i ⋙ (p ⋙ k) :=
  Functor.isoWhiskerLeft pC h ≪≫
    (Functor.associator pC r k).symm ≪≫
    Functor.isoWhiskerRight e k ≪≫ Functor.associator i p k

#print axioms strictIngressLiftedPasting31
#print axioms strictIngressRawPasting31
end HigherReconstruction.PointRecovery.Morita.TableHomLift31
end
