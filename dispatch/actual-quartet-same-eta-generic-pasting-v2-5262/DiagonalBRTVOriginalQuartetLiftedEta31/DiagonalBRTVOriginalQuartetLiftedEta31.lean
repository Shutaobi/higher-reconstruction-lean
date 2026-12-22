import HigherReconstruction.DiagonalBRTVOriginalHZeroCancelWhiskerEquiv31

/-! Relate the inverse actual quartet after H⁰ resizing to its
lifted normalization, using the same explicit endpoint lift
equivalences. This is not dg lowering of a large route. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.TableHomLift31
open CategoryTheory
universe a b c d
variable {A : Type a} {B : Type b} {C : Type c} {D : Type d}
variable [_root_.CategoryTheory.Category A] [_root_.CategoryTheory.Category B]
  [_root_.CategoryTheory.Category C] [_root_.CategoryTheory.Category D]

def originalQuartetLiftedEtaOfSmall31 (upSY : A ≌ B) (Q : B ≌ D) (upMF : C ≌ D) (Cok : C ⥤ A)
    (h : ((upSY.trans Q).trans upMF.symm).inverse ≅ Cok) :
    upMF.functor ⋙ Q.inverse ≅ Cok ⋙ upSY.functor :=
  (Functor.rightUnitor (upMF.functor ⋙ Q.inverse)).symm ≪≫
    Functor.isoWhiskerLeft (upMF.functor ⋙ Q.inverse) upSY.counitIso.symm ≪≫
    (Functor.associator (upMF.functor ⋙ Q.inverse) upSY.inverse upSY.functor).symm ≪≫
    Functor.isoWhiskerRight (Functor.associator upMF.functor Q.inverse upSY.inverse)
      upSY.functor ≪≫ Functor.isoWhiskerRight h upSY.functor

#print axioms originalQuartetLiftedEtaOfSmall31
end HigherReconstruction.PointRecovery.Morita.TableHomLift31
end
