import HigherReconstruction.DiagonalBRTVOriginalQuartetCommonTail31

/-! Paste the exact named stage-zero Θ into the actual common tail.
The ordinary comparison goes through the given expanded quartet;
its inverse normalization is the ordinary η of this same route. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.TableHomLift31
open CategoryTheory
universe a b c d e j t y k₀
variable {A : Type a} {B : Type b} {C : Type c} {D : Type d} {E : Type e}
  {J : Type j} {M : Type t} {Y : Type y} {K : Type k₀}
variable [_root_.CategoryTheory.Category A] [_root_.CategoryTheory.Category B]
  [_root_.CategoryTheory.Category C] [_root_.CategoryTheory.Category D] [_root_.CategoryTheory.Category E]
  [_root_.CategoryTheory.Category J] [_root_.CategoryTheory.Category M] [_root_.CategoryTheory.Category Y]
  [_root_.CategoryTheory.Category K]

abbrev originalQuartetEquivalence31
    (l : A ≌ B) (p : A ≌ C) (q : D ≌ C) (r : D ≌ E) : B ≌ E :=
  l.symm.trans (p.trans (q.symm.trans r))

abbrev originalQuartetSmallOrdinaryEquivalence31
    (l : A ≌ B) (p : A ≌ C) (q : D ≌ C) (r : D ≌ E)
    (upSY : Y ≌ B) (upMF : M ≌ E) : Y ≌ M :=
  (upSY.trans (originalQuartetEquivalence31 l p q r)).trans upMF.symm

def originalQuartetForwardComparison31
    (l : A ≌ B) (p : A ≌ C) (q : D ≌ C) (r : D ≌ E)
    (upSY : Y ≌ B) (upMF : M ≌ E) (Θ : J ≌ Y) (W : J ⥤ A)
    (N : J ⥤ K) (Fold : K ⥤ M)
    (left : W ⋙ l.functor ≅ Θ.functor ⋙ upSY.functor)
    (tail : W ⋙ (p.functor ⋙ (q.inverse ⋙ (r.functor ⋙ upMF.inverse))) ≅ N ⋙ Fold) :
    (originalQuartetSmallOrdinaryEquivalence31 l p q r upSY upMF).functor ≅
      Θ.inverse ⋙ (N ⋙ Fold) := by
  let T := p.functor ⋙ (q.inverse ⋙ (r.functor ⋙ upMF.inverse))
  let e : (Θ.functor ⋙ upSY.functor) ⋙ l.inverse ≅ W :=
    Functor.isoWhiskerRight left.symm l.inverse ≪≫ Functor.associator W l.functor l.inverse ≪≫
      Functor.isoWhiskerLeft W l.unitIso.symm ≪≫ Functor.rightUnitor W
  let E : Θ.functor ⋙ (upSY.functor ⋙ (l.inverse ⋙ T)) ≅ Θ.functor ⋙ (Θ.inverse ⋙ (N ⋙ Fold)) :=
    (Functor.associator Θ.functor upSY.functor (l.inverse ⋙ T)).symm ≪≫
      (Functor.associator (Θ.functor ⋙ upSY.functor) l.inverse T).symm ≪≫
      Functor.isoWhiskerRight e T ≪≫ tail ≪≫
      (Functor.leftUnitor (N ⋙ Fold)).symm ≪≫ Functor.isoWhiskerRight Θ.unitIso (N ⋙ Fold) ≪≫
      Functor.associator Θ.functor Θ.inverse (N ⋙ Fold)
  let H := p.functor ⋙ (q.inverse ⋙ r.functor)
  let rebracket : (originalQuartetSmallOrdinaryEquivalence31 l p q r upSY upMF).functor ≅
      upSY.functor ⋙ (l.inverse ⋙ T) :=
    Functor.associator upSY.functor (l.inverse ⋙ H) upMF.inverse ≪≫
      Functor.isoWhiskerLeft upSY.functor (Functor.associator l.inverse H upMF.inverse) ≪≫
      Functor.isoWhiskerLeft upSY.functor (Functor.isoWhiskerLeft l.inverse
        (Functor.associator p.functor (q.inverse ⋙ r.functor) upMF.inverse ≪≫
          Functor.isoWhiskerLeft p.functor (Functor.associator q.inverse r.functor upMF.inverse)))
  exact rebracket ≪≫ originalHZeroCancelLeftViaEquiv31 Θ _ _ E

def originalCokerNormalizeInverse31 (T : Y ≌ M) (Cok : M ⥤ Y)
    (h : Cok ⋙ T.functor ≅ 𝟭 M) : T.inverse ≅ Cok :=
  (originalHZeroCancelRightViaEquiv31 T Cok T.inverse (h ≪≫ T.counitIso.symm)).symm

#print axioms originalQuartetForwardComparison31
#print axioms originalCokerNormalizeInverse31
end HigherReconstruction.PointRecovery.Morita.TableHomLift31
end
