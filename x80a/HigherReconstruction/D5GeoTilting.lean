import HigherReconstruction.D5GeoGenerator
import HigherReconstruction.D5GeoCechPositive

/-!
# Self-Ext and generation after both pullbacks

The comparison of positive morphism groups with Čech cohomology, and
negative vanishing for bundles in degree zero, are the external inputs
here. Positive vanishing is not among them.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry

namespace Generation
open CategoryTheory CategoryTheory.Limits

variable {C D E : Type*} [Category C] [Category D] [Category E]
  {S : ℤ → C ⥤ C} {T : ℤ → D ⥤ D} {V : ℤ → E ⥤ E}


def Tilts (S : ℤ → C ⥤ C) (U : C) : Prop :=
  Detects S U ∧ ∀ i : ℤ, i ≠ 0 → Subsingleton (U ⟶ (S i).obj U)

open Cech
universe u
variable {R X Y : Type*} [CommRing R] [AddCommGroup X] [AddCommGroup Y] [Module R X] [Module R Y]
  {M : ℕ → Type u} [∀ n, AddCommGroup (M n)] [∀ n, Module R (M n)]
  {i : X →ₗ[R] Y} {d₀ : Y →ₗ[R] M 0} {d : ∀ n, M n →ₗ[R] M (n+1)}

theorem tilts {U : C} (u : Detects S U) (h : Augmented i d₀ d)
    (neg : ∀ r : ℤ, r < 0 → Subsingleton (U ⟶ (S r).obj U))
    (ext : ∀ n : ℕ, (U ⟶ (S (n+1)).obj U) ≃ positive d₀ d n) :
    Tilts S U := by
  refine ⟨u,?_⟩
  intro r hr
  by_cases hn : r < 0
  · exact neg r hn
  have e : r = (↑(r-1).toNat : ℤ) + 1 := by omega
  rw [e]
  exact (Equiv.subsingleton_congr (ext _)).mpr (no_positive h _)

theorem after_both [HasZeroMorphisms D] [HasZeroMorphisms E]
    {F : C ⥤ D} {G : D ⥤ C} [G.ReflectsIsomorphisms]
    {P : D ⥤ E} {Q : E ⥤ D} [Q.ReflectsIsomorphisms]
    (a : F ⊣ G) (b : P ⊣ Q)
    (s : ∀ i, T i ⋙ G ≅ G ⋙ S i) (t : ∀ i, V i ⋙ Q ≅ Q ⋙ T i)
    {U : C} (u : Detects S U) 
    (h : Augmented i d₀ d)
    (neg : ∀ r : ℤ, r < 0 → Subsingleton (P.obj (F.obj U) ⟶ (V r).obj (P.obj (F.obj U))))
    (ext : ∀ n : ℕ, (P.obj (F.obj U) ⟶ (V (n+1)).obj (P.obj (F.obj U))) ≃ positive d₀ d n) :
    Detects T (F.obj U) ∧ Tilts V (P.obj (F.obj U)) :=
  ⟨(twice a b s t u).1,tilts (twice a b s t u).2 h neg ext⟩

end Generation

end HigherReconstruction.D5Contact.Formal.Geometry
