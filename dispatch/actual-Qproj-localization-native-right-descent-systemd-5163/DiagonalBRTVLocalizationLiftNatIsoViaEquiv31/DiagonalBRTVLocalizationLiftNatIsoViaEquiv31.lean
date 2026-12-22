import Mathlib.CategoryTheory.Localization.Equivalence
import Mathlib.CategoryTheory.Whiskering

/-! Descend an ordinary natural iso using a known literal
localization and an actual equivalent presentation of its target.
No surjectivity lemma for the intermediate Hom quotient is needed. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.TableHomLift31
open CategoryTheory
universe a b c d
variable {A : Type a} {B : Type b} {C : Type c} {D : Type d}
variable [Category A] [Category B] [Category C] [Category D]

def liftNatIsoViaEquiv31 (Q : A ⥤ B) (W : MorphismProperty A) [Q.IsLocalization W]
    (E : B ≌ C) (J : A ⥤ C) (j : J ≅ Q ⋙ E.functor)
    (G H : C ⥤ D) (e : J ⋙ G ≅ J ⋙ H) : G ≅ H := by
  let t : Q ⋙ (E.functor ⋙ G) ≅ Q ⋙ (E.functor ⋙ H) :=
    (Functor.associator Q E.functor G).symm ≪≫
      Functor.isoWhiskerRight j.symm G ≪≫ e ≪≫ Functor.isoWhiskerRight j H ≪≫
        Functor.associator Q E.functor H
  let l := Localization.liftNatIso Q W _ _ (E.functor ⋙ G) (E.functor ⋙ H) t
  exact (Functor.leftUnitor G).symm ≪≫
    Functor.isoWhiskerRight E.counitIso.symm G ≪≫
    Functor.associator E.inverse E.functor G ≪≫
    Functor.isoWhiskerLeft E.inverse l ≪≫
    (Functor.associator E.inverse E.functor H).symm ≪≫
    Functor.isoWhiskerRight E.counitIso H ≪≫ Functor.leftUnitor H

#print axioms liftNatIsoViaEquiv31
end HigherReconstruction.PointRecovery.Morita.TableHomLift31
end
