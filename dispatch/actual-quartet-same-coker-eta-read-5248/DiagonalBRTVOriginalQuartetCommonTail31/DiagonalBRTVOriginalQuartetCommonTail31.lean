import HigherReconstruction.DiagonalBRTVOriginalHZeroCancelWhiskerEquiv31

/-! The ordinary tail pasting of the exact four-edge dg comparison.
Needed inputs are the actual native middle and actual Fold-readback
isos. The identifications use the counits of these same equivalences. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.TableHomLift31
open CategoryTheory
universe a b c d e j t
variable {A : Type a} {C : Type b} {D : Type c} {E : Type d} {K : Type e} {J : Type j} {M : Type t}
variable [_root_.CategoryTheory.Category A] [_root_.CategoryTheory.Category C]
  [_root_.CategoryTheory.Category D] [_root_.CategoryTheory.Category E] [_root_.CategoryTheory.Category K]
  [_root_.CategoryTheory.Category J] [_root_.CategoryTheory.Category M]

def originalQuartetCommonTail31
    (P : A ≌ C) (Q : D ≌ C) (R : D ≌ E) (U : D ≌ K)
    (W : J ⥤ A) (N : J ⥤ K) (Fold : K ⥤ M) (down : E ⥤ M)
    (mid : W ⋙ P.functor ≅ N ⋙ (U.inverse ⋙ Q.functor))
    (read : R.functor ⋙ down ≅ U.functor ⋙ Fold) :
    W ⋙ (P.functor ⋙ (Q.inverse ⋙ (R.functor ⋙ down))) ≅ N ⋙ Fold := by
  let F := R.functor ⋙ down
  let q : Q.functor ⋙ (Q.inverse ⋙ F) ≅ F :=
    (Functor.associator Q.functor Q.inverse F).symm ≪≫
      Functor.isoWhiskerRight Q.unitIso.symm F ≪≫ Functor.leftUnitor F
  let r : U.inverse ⋙ F ≅ Fold :=
    Functor.isoWhiskerLeft U.inverse read ≪≫ (Functor.associator U.inverse U.functor Fold).symm ≪≫
      Functor.isoWhiskerRight U.counitIso Fold ≪≫ Functor.leftUnitor Fold
  let t : (U.inverse ⋙ Q.functor) ⋙ (Q.inverse ⋙ F) ≅ Fold :=
    Functor.associator U.inverse Q.functor (Q.inverse ⋙ F) ≪≫ Functor.isoWhiskerLeft U.inverse q ≪≫ r
  exact (Functor.associator W P.functor (Q.inverse ⋙ F)).symm ≪≫
    Functor.isoWhiskerRight mid (Q.inverse ⋙ F) ≪≫
    Functor.associator N (U.inverse ⋙ Q.functor) (Q.inverse ⋙ F) ≪≫ Functor.isoWhiskerLeft N t

#print axioms originalQuartetCommonTail31
end HigherReconstruction.PointRecovery.Morita.TableHomLift31
end
