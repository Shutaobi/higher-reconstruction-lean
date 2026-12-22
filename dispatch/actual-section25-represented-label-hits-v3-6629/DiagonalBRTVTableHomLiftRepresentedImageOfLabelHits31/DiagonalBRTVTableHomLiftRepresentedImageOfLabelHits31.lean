import HigherReconstruction.DiagonalBRTVTableHomLiftRepresentedImageOfRawSurj31

/-! The pointwise checker has a fixed explicit label carrier, independent
of the concrete functor-object calculation. Transport only at abstract T. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.TableHomLift31
open CategoryTheory
universe u t b
variable {k : Type u} [Field k] {O : Type (u+1)} {D : Type t}
variable [CategoryTheory.Category.{b} D] {T : Table.{u,u,u+1} k O}

def homClassAtLabels31 (T : Table.{u,u,u+1} k O) {A A' B B' : O}
    (hA : A = A') (hB : B = B') : T.Hom A B 0 ≃ T.Hom A' B' 0 := by
  cases hA
  cases hB
  exact Equiv.refl _

theorem drinfeld34RepresentedConeFamily_eq_rawImageOfLabelHits31
    (S₀ : D ⥤ Table.OriginalHZeroObj31 T) (o : D → O)
    (label : ∀ A, (S₀.obj A).val = o A)
    (raw : ∀ {A B : D}, (A ⟶ B) → T.Hom (o A) (o B) 0)
    (read : ∀ {A B : D} (f : A ⟶ B),
      homClassAtLabels31 T (label A) (label B) (S₀.map f) = raw f)
    (hit : ∀ {A B : D} (x : T.Hom (o A) (o B) 0), ∃ f : A ⟶ B, raw f = x)
    (mark : O → Prop) (W : MorphismProperty D)
    (hObj : Function.Surjective S₀.obj)
    (check : ∀ {A B : D} (f : A ⟶ B),
      Table.drinfeld34RepresentedConeFamily31 (liftTable T) mark
        ((S₀ ⋙ liftTableHZeroUp31 T).map f) ↔ W f) :
    Table.drinfeld34RepresentedConeFamily31 (liftTable T) mark =
      W.map (S₀ ⋙ liftTableHZeroUp31 T) := by
  have hHom : ∀ A B : D, Function.Surjective (S₀.map (X:=A) (Y:=B)) := by
    intro A B x
    let e := homClassAtLabels31 T (label A) (label B)
    obtain ⟨f, hf⟩ := hit (A:=A) (B:=B) (e x)
    have he : e (S₀.map f) = raw f := read f
    exact ⟨f, e.injective (he.trans hf)⟩
  exact drinfeld34RepresentedConeFamily_eq_rawImageOfSurj31 S₀ mark W hObj hHom check

#print axioms homClassAtLabels31
#print axioms drinfeld34RepresentedConeFamily_eq_rawImageOfLabelHits31
end HigherReconstruction.PointRecovery.Morita.TableHomLift31
