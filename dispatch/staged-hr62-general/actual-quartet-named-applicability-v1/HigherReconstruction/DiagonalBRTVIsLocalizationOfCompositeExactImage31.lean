import Mathlib.CategoryTheory.Localization.Predicate

/-! Cancel the first ordinary localization when the second divisor is
the exact image of the divisor of the composite. This proof only uses
the fixed Predicate API (no extra Mathlib compiled module). -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.TableHomLift31
open CategoryTheory
universe a b c a' b' c'
variable {A : Type a} {B : Type b} {C : Type c}
variable [CategoryTheory.Category.{a'} A] [CategoryTheory.Category.{b'} B] [CategoryTheory.Category.{c'} C]

theorem isLocalization_of_composite_exactImage31
    (P : A ⥤ B) (Q : B ⥤ C)
    (W₁ : MorphismProperty A) (W₂ : MorphismProperty B) (W : MorphismProperty A)
    [P.IsLocalization W₁] [(P ⋙ Q).IsLocalization W] (hW : W₂ = W.map P) :
    Q.IsLocalization W₂ := by
  have ht := (MorphismProperty.IsInvertedBy.map_iff W P Q).mpr
    (Localization.inverts (P ⋙ Q) W)
  have hQ : W₂.IsInvertedBy Q := hW.symm ▸ ht
  have hV : W.IsInvertedBy (P ⋙ W₂.Q) := by
    intro X Y f hf
    have hG : W₂ (P.map f) := hW.symm ▸ W.map_mem_map P f hf
    exact W₂.Q_inverts (P.map f) hG
  let U := Localization.Construction.lift Q hQ
  let V := Localization.lift (P ⋙ W₂.Q) hV (P ⋙ Q)
  let eU : W₂.Q ⋙ U ≅ Q := eqToIso (Localization.Construction.fac Q hQ)
  let eV : (P ⋙ Q) ⋙ V ≅ P ⋙ W₂.Q := Localization.fac (P ⋙ W₂.Q) hV (P ⋙ Q)
  let j : Q ⋙ V ≅ W₂.Q :=
    Localization.liftNatIso P W₁ (P ⋙ (Q ⋙ V)) (P ⋙ W₂.Q) (Q ⋙ V) W₂.Q
      ((Functor.associator P Q V).symm ≪≫ eV)
  let j₀ : U ⋙ V ≅ 𝟭 W₂.Localization :=
    Localization.liftNatIso W₂.Q W₂ (W₂.Q ⋙ (U ⋙ V)) W₂.Q (U ⋙ V) (𝟭 _)
      ((Functor.associator W₂.Q U V).symm ≪≫ Functor.isoWhiskerRight eU V ≪≫ j)
  let j₁ : V ⋙ U ≅ 𝟭 C :=
    Localization.liftNatIso (P ⋙ Q) W ((P ⋙ Q) ⋙ (V ⋙ U)) (P ⋙ Q) (V ⋙ U) (𝟭 _)
      ((Functor.associator (P ⋙ Q) V U).symm ≪≫ Functor.isoWhiskerRight eV U ≪≫
        Functor.associator P W₂.Q U ≪≫ Functor.isoWhiskerLeft P eU)
  exact ⟨hQ,(CategoryTheory.Equivalence.mk U V j₀.symm j₁).isEquivalence_functor⟩

#print axioms isLocalization_of_composite_exactImage31
end HigherReconstruction.PointRecovery.Morita.TableHomLift31
end
