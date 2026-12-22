import Mathlib.CategoryTheory.MorphismProperty.Basic
import Mathlib.CategoryTheory.Functor.FullyFaithful

/-! The killed labels in a genuine ordinary hull are the replete
image of the specified actual fully faithful inclusion. A
represented cone displayed in the hull has the same label test. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita
open CategoryTheory
variable {C CH : Type*} [Category C] [Category CH]

def drinfeldHullRepleteLabels31 (I : C ⥤ CH) (P : C → Prop) (Y : CH) : Prop :=
  ∃ A : C, P A ∧ Nonempty (I.obj A ≅ Y)

theorem drinfeldHullRepleteLabels_iso31 (I : C ⥤ CH) (P : C → Prop) {Y Z : CH} (e : Y ≅ Z) :
    drinfeldHullRepleteLabels31 I P Y ↔ drinfeldHullRepleteLabels31 I P Z := by
  constructor
  · rintro ⟨A,h,⟨a⟩⟩
    exact ⟨A,h,⟨a ≪≫ e⟩⟩
  · rintro ⟨A,h,⟨a⟩⟩
    exact ⟨A,h,⟨a ≪≫ e.symm⟩⟩

theorem drinfeldHullRepleteLabels_obj31 (I : C ⥤ CH) [I.Full] [I.Faithful]
    (P : C → Prop) (hP : ∀ {A B : C}, (A ≅ B) → (P A ↔ P B)) (X : C) :
    drinfeldHullRepleteLabels31 I P (I.obj X) ↔ P X := by
  constructor
  · rintro ⟨A,hA,⟨e⟩⟩
    exact (hP (I.preimageIso e)).mp hA
  · intro hX
    exact ⟨X,hX,⟨Iso.refl _⟩⟩

def drinfeldHullConeDenom31 (I : C ⥤ CH) (P : C → Prop) (cone : CategoryTheory.Arrow CH → CH) :
    MorphismProperty CH :=
  fun _ _ f => drinfeldHullRepleteLabels31 I P (cone (CategoryTheory.Arrow.mk f))

theorem drinfeldHullConeDenom_respectsIso31 (I : C ⥤ CH) (P : C → Prop)
    (cone : CategoryTheory.Arrow CH → CH)
    (cIso : ∀ {f g : CategoryTheory.Arrow CH}, (f ≅ g) → Nonempty (cone f ≅ cone g)) :
    (drinfeldHullConeDenom31 I P cone).RespectsIso := by
  apply MorphismProperty.RespectsIso.of_respects_arrow_iso
  intro f g e hf
  have e' : CategoryTheory.Arrow.mk f.hom ≅ CategoryTheory.Arrow.mk g.hom := e
  obtain ⟨j⟩ := cIso e'
  exact (drinfeldHullRepleteLabels_iso31 I P j).mp hf

theorem drinfeldHullConeDenom_on_map31 (I : C ⥤ CH) [I.Full] [I.Faithful]
    (P : C → Prop) (hP : ∀ {A B : C}, (A ≅ B) → (P A ↔ P B))
    (cone : CategoryTheory.Arrow CH → CH) {A B Z : C} (f : A ⟶ B)
    (e : I.obj Z ≅ cone (CategoryTheory.Arrow.mk (I.map f))) :
    (drinfeldHullConeDenom31 I P cone) (I.map f) ↔ P Z :=
  (drinfeldHullRepleteLabels_iso31 I P e).symm.trans (drinfeldHullRepleteLabels_obj31 I P hP Z)

#print axioms drinfeldHullRepleteLabels_iso31
#print axioms drinfeldHullRepleteLabels_obj31
#print axioms drinfeldHullConeDenom_respectsIso31
#print axioms drinfeldHullConeDenom_on_map31
end HigherReconstruction.PointRecovery.Morita
end
