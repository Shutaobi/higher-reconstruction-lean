import HigherReconstruction.DiagonalBRTVOriginalHZeroCancelWhiskerEquiv31

/-! Cancel the fixed left equivalence in one rectangle for the
actual original comparison. This is a functor-level coherence,
not a construction of any missing dg map. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.TableHomLift31
open CategoryTheory
universe a b c d z
variable {A₀ : Type a} {B₀ : Type b} {A : Type c} {B : Type d} {Z : Type z}
variable [_root_.CategoryTheory.Category A₀] [_root_.CategoryTheory.Category B₀]
  [_root_.CategoryTheory.Category A] [_root_.CategoryTheory.Category B] [_root_.CategoryTheory.Category Z]

def quartetInverseRectangle31 (P₀ : A₀ ≌ B₀) (P : A ≌ B)
    (U : A₀ ⥤ A) (V : B₀ ⥤ B) (F₀ : A₀ ⥤ Z) (F : A ⥤ Z)
    (p : P₀.functor ⋙ V ≅ U ⋙ P.functor) (f : F₀ ≅ U ⋙ F) :
    P₀.inverse ⋙ F₀ ≅ V ⋙ (P.inverse ⋙ F) := by
  let p₀ : P₀.functor ⋙ (P₀.inverse ⋙ F₀) ≅ F₀ :=
    (Functor.associator P₀.functor P₀.inverse F₀).symm ≪≫
      Functor.isoWhiskerRight P₀.unitIso.symm F₀ ≪≫ Functor.leftUnitor F₀
  let q : P.functor ⋙ (P.inverse ⋙ F) ≅ F :=
    (Functor.associator P.functor P.inverse F).symm ≪≫
      Functor.isoWhiskerRight P.unitIso.symm F ≪≫ Functor.leftUnitor F
  let K := P.inverse ⋙ F
  let e : P₀.functor ⋙ (V ⋙ K) ≅ U ⋙ F :=
    (Functor.associator P₀.functor V K).symm ≪≫ Functor.isoWhiskerRight p K ≪≫
      Functor.associator U P.functor K ≪≫ Functor.isoWhiskerLeft U q
  exact originalHZeroCancelLeftViaEquiv31 P₀ _ _ (p₀ ≪≫ f ≪≫ e.symm)

#print axioms quartetInverseRectangle31
end HigherReconstruction.PointRecovery.Morita.TableHomLift31
end
