import HigherReconstruction.DiagonalBRTVQuartetInverseRectangle31
import HigherReconstruction.DiagonalBRTVOriginalQuartetForwardCoker31

/-! Paste the four typed ordinary squares of the actual comparison.
This is used twice: the exact directed lowering squares and then
the actual small-image-to-original quartet squares. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.TableHomLift31
open CategoryTheory
universe a b c d e a₀ b₀ c₀ d₀ e₀
variable {A : Type a} {B : Type b} {C : Type c} {Y : Type d} {M : Type e}
variable {A₀ : Type a₀} {B₀ : Type b₀} {C₀ : Type c₀} {Y₀ : Type d₀} {M₀ : Type e₀}
variable [_root_.CategoryTheory.Category A] [_root_.CategoryTheory.Category B]
  [_root_.CategoryTheory.Category C] [_root_.CategoryTheory.Category Y] [_root_.CategoryTheory.Category M]
variable [_root_.CategoryTheory.Category A₀] [_root_.CategoryTheory.Category B₀]
  [_root_.CategoryTheory.Category C₀] [_root_.CategoryTheory.Category Y₀] [_root_.CategoryTheory.Category M₀]

def quartetInverseRebracket31 (l : A ≌ Y) (p : A ≌ B) (q : C ≌ B) (r : C ≌ M) :
    (originalQuartetEquivalence31 l p q r).inverse ≅
      r.inverse ⋙ (q.functor ⋙ (p.inverse ⋙ l.functor)) :=
  Functor.associator (r.inverse ⋙ q.functor) p.inverse l.functor ≪≫
    Functor.associator r.inverse q.functor (p.inverse ⋙ l.functor)

def quartetCokerVerticalIso31
    (l₀ : A₀ ≌ Y₀) (p₀ : A₀ ≌ B₀) (q₀ : C₀ ≌ B₀) (r₀ : C₀ ≌ M₀)
    (l : A ≌ Y) (p : A ≌ B) (q : C ≌ B) (r : C ≌ M)
    (a : A₀ ⥤ A) (b : B₀ ⥤ B) (c : C₀ ⥤ C) (y : Y₀ ⥤ Y) (m : M₀ ⥤ M)
    (hl : l₀.functor ⋙ y ≅ a ⋙ l.functor) (hp : p₀.functor ⋙ b ≅ a ⋙ p.functor)
    (hq : q₀.functor ⋙ b ≅ c ⋙ q.functor) (hr : r₀.functor ⋙ m ≅ c ⋙ r.functor) :
    (originalQuartetEquivalence31 l₀ p₀ q₀ r₀).inverse ⋙ y ≅
      m ⋙ (originalQuartetEquivalence31 l p q r).inverse := by
  let L := l₀.functor ⋙ y
  let W := p₀.inverse ⋙ L
  let K := p.inverse ⋙ l.functor
  let u : W ≅ b ⋙ K := quartetInverseRectangle31 p₀ p a b L l.functor hp hl
  let J := q₀.functor ⋙ W
  let t : J ≅ c ⋙ (q.functor ⋙ K) :=
    Functor.isoWhiskerLeft q₀.functor u ≪≫ (Functor.associator q₀.functor b K).symm ≪≫
      Functor.isoWhiskerRight hq K ≪≫ Functor.associator c q.functor K
  let j : r₀.inverse ⋙ J ≅ m ⋙ (r.inverse ⋙ (q.functor ⋙ K)) :=
    quartetInverseRectangle31 r₀ r c m J (q.functor ⋙ K) hr t
  exact Functor.isoWhiskerRight (quartetInverseRebracket31 l₀ p₀ q₀ r₀) y ≪≫
    Functor.associator r₀.inverse (q₀.functor ⋙ (p₀.inverse ⋙ l₀.functor)) y ≪≫
    Functor.isoWhiskerLeft r₀.inverse
      (Functor.associator q₀.functor (p₀.inverse ⋙ l₀.functor) y ≪≫
        Functor.isoWhiskerLeft q₀.functor (Functor.associator p₀.inverse l₀.functor y)) ≪≫
    j ≪≫ Functor.isoWhiskerLeft m (quartetInverseRebracket31 l p q r).symm

#print axioms quartetInverseRebracket31
#print axioms quartetCokerVerticalIso31
end HigherReconstruction.PointRecovery.Morita.TableHomLift31
end
