import Mathlib.CategoryTheory.Equivalence
import Mathlib.CategoryTheory.Whiskering

/-! Cancel the actual whiskered equivalence using its own unit or
counit, not category identification or choice of arrow representatives. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.TableHomLift31
open CategoryTheory
universe a b c
variable {A : Type a} {B : Type b} {C : Type c}
variable [_root_.CategoryTheory.Category A] [_root_.CategoryTheory.Category B]
  [_root_.CategoryTheory.Category C]

def originalHZeroCancelRightViaEquiv31 (E : B ≌ C) (F G : A ⥤ B)
    (h : F ⋙ E.functor ≅ G ⋙ E.functor) : F ≅ G :=
  (Functor.rightUnitor F).symm ≪≫ Functor.isoWhiskerLeft F E.unitIso ≪≫
  (Functor.associator F E.functor E.inverse).symm ≪≫
  Functor.isoWhiskerRight h E.inverse ≪≫ Functor.associator G E.functor E.inverse ≪≫
  Functor.isoWhiskerLeft G E.unitIso.symm ≪≫ Functor.rightUnitor G

def originalHZeroCancelLeftViaEquiv31 (E : A ≌ B) (F G : B ⥤ C)
    (h : E.functor ⋙ F ≅ E.functor ⋙ G) : F ≅ G :=
  (Functor.leftUnitor F).symm ≪≫ Functor.isoWhiskerRight E.counitIso.symm F ≪≫
  Functor.associator E.inverse E.functor F ≪≫ Functor.isoWhiskerLeft E.inverse h ≪≫
  (Functor.associator E.inverse E.functor G).symm ≪≫
  Functor.isoWhiskerRight E.counitIso G ≪≫ Functor.leftUnitor G

#print axioms originalHZeroCancelRightViaEquiv31
#print axioms originalHZeroCancelLeftViaEquiv31
end HigherReconstruction.PointRecovery.Morita.TableHomLift31
end
