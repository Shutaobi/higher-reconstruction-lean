import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms
import Mathlib.CategoryTheory.Functor.ReflectsIso.Basic

/-!
# Conservativity and the generator argument for both affine projections

Use the actual Hom equivalence of each adjunction. The family of shift
functors can be arbitrary: coherence for their composition is not used.
The input about affine pushforward is reflection of isomorphisms, not
a generation statement.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry

namespace Generation
open CategoryTheory CategoryTheory.Limits

variable {C D E : Type*} [Category C] [Category D] [Category E]
  {S : ℤ → C ⥤ C} {T : ℤ → D ⥤ D} {V : ℤ → E ⥤ E}

def Detects (S : ℤ → C ⥤ C) (U : C) :=
  ∀ X : C, (∀ i : ℤ, Subsingleton (U ⟶ (S i).obj X)) → IsZero X

theorem reflects [HasZeroMorphisms D] (G : D ⥤ C) [G.ReflectsIsomorphisms]
    {X : D} (h : IsZero (G.obj X)) : IsZero X := by
  haveI : IsIso (G.map (0 : X ⟶ X)) := by
    rw [h.eq_of_src (G.map (0 : X ⟶ X)) (𝟙 _)]
    infer_instance
  haveI := isIso_of_reflects_iso (0 : X ⟶ X) G
  exact IsZero.of_mono_zero X X

theorem shifted {F : C ⥤ D} {G : D ⥤ C} (a : F ⊣ G)
    (s : ∀ i, T i ⋙ G ≅ G ⋙ S i) (U : C) (X : D) (i : ℤ) :
    Subsingleton (F.obj U ⟶ (T i).obj X) ↔ Subsingleton (U ⟶ (S i).obj (G.obj X)) :=
  Equiv.subsingleton_congr ((a.homEquiv U ((T i).obj X)).trans ((s i).app X).homToEquiv)

theorem pull [HasZeroMorphisms D] {F : C ⥤ D} {G : D ⥤ C} [G.ReflectsIsomorphisms]
    (a : F ⊣ G) (s : ∀ i, T i ⋙ G ≅ G ⋙ S i) {U : C} (u : Detects S U) :
    Detects T (F.obj U) :=
  fun X h => reflects G (u (G.obj X) fun i => (shifted a s U X i).mp (h i))

theorem twice [HasZeroMorphisms D] [HasZeroMorphisms E]
    {F : C ⥤ D} {G : D ⥤ C} [G.ReflectsIsomorphisms]
    {P : D ⥤ E} {Q : E ⥤ D} [Q.ReflectsIsomorphisms]
    (a : F ⊣ G) (b : P ⊣ Q)
    (s : ∀ i, T i ⋙ G ≅ G ⋙ S i) (t : ∀ i, V i ⋙ Q ≅ Q ⋙ T i)
    {U : C} (u : Detects S U) :
    Detects T (F.obj U) ∧ Detects V (P.obj (F.obj U)) :=
  ⟨pull a s u,pull b t (pull a s u)⟩

end Generation

end HigherReconstruction.D5Contact.Formal.Geometry
