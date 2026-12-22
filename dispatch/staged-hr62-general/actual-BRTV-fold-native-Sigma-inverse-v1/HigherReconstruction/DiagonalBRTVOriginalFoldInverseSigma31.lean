import Mathlib.CategoryTheory.Equivalence
import Mathlib.CategoryTheory.Whiskering

/-! Two exact adjoint equivalences fix the route of the actual Fold.
The inverse on literal H⁰ is the inverse of the specified Sigma,
not an equivalence chosen from equality of object types. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita
open CategoryTheory
universe a b c d a' b' c' d'
variable {A : Type a} {B : Type b} {C : Type c} {D : Type d}
variable [Category.{a'} A] [Category.{b'} B] [Category.{c'} C] [Category.{d'} D]

abbrev originalFoldThroughEquiv31 (E : A ≌ C) (N : A ≌ B) (H : B ⥤ D) : C ⥤ D :=
  E.inverse ⋙ (N.functor ⋙ H)

def originalFoldThroughEquiv_fac31 (E : A ≌ C) (N : A ≌ B) (H : B ⥤ D) :
    E.functor ⋙ originalFoldThroughEquiv31 E N H ≅ N.functor ⋙ H :=
  (Functor.associator E.functor E.inverse (N.functor ⋙ H)).symm ≪≫
    Functor.isoWhiskerRight E.unitIso.symm (N.functor ⋙ H) ≪≫
    Functor.leftUnitor (N.functor ⋙ H)

def originalInverseOfEquiv31 (S : D ≌ C) (G : C ⥤ D)
    (h : S.functor ⋙ G ≅ 𝟭 D) : G ≅ S.inverse :=
  (Functor.leftUnitor G).symm ≪≫ Functor.isoWhiskerRight S.counitIso.symm G ≪≫
    Functor.associator S.inverse S.functor G ≪≫
    Functor.isoWhiskerLeft S.inverse h ≪≫ Functor.rightUnitor S.inverse

def originalFoldInverseSigma31 (E : A ≌ C) (N : A ≌ B) (S : D ≌ C) (H : B ⥤ D)
    (h : S.functor ⋙ originalFoldThroughEquiv31 E N H ≅ 𝟭 D) :
    H ≅ (N.inverse ⋙ E.functor) ⋙ S.inverse :=
  (Functor.leftUnitor H).symm ≪≫ Functor.isoWhiskerRight N.counitIso.symm H ≪≫
    Functor.associator N.inverse N.functor H ≪≫
    Functor.isoWhiskerLeft N.inverse (originalFoldThroughEquiv_fac31 E N H).symm ≪≫
    (Functor.associator N.inverse E.functor (originalFoldThroughEquiv31 E N H)).symm ≪≫
    Functor.isoWhiskerLeft (N.inverse ⋙ E.functor)
      (originalInverseOfEquiv31 S _ h)

#print axioms originalFoldThroughEquiv_fac31
#print axioms originalInverseOfEquiv31
#print axioms originalFoldInverseSigma31
end HigherReconstruction.PointRecovery.Morita
end
