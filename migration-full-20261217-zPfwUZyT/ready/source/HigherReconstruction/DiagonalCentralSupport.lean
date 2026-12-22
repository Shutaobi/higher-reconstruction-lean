import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.CategoryTheory.Endomorphism
import Mathlib.RingTheory.Nilpotent.Defs

/-!
# The precise part of exactness used to transport closed-point support

Shift is the family of additive translations. Each distinguished triangle
provides exactness of Hom(W,−) at the middle term. We take the closure under
shifts, extensions and summands in the actual preadditive category. A rotated
cone triangle is an extension of the shifted source by the target.
-/
noncomputable section
namespace HigherReconstruction.GeneratorAction
open CategoryTheory
universe u v
variable {C : Type u} [Category.{v} C] [Preadditive C] {X Y Z : C}

structure Triangles (C : Type u) [Category.{v} C] [Preadditive C] where
  shift : ℤ → C ⥤ C
  preserves : ∀ n, (shift n).Additive
  triangle : ∀ {X Y Z : C}, (X ⟶ Y) → (Y ⟶ Z) → Prop
  exact : ∀ {X Y Z W : C} {i : X ⟶ Y} {p : Y ⟶ Z},
    triangle i p → ∀ t : W ⟶ Y, t ≫ p = 0 → ∃ s : W ⟶ X, s ≫ i = t

namespace Triangles
variable (T : Triangles C)

inductive Thick (G : C) : C → Prop where
  | base : Thick G G
  | translate {X} (a : Thick G X) (n : ℤ) : Thick G ((T.shift n).obj X)
  | summand {X Y} (a : Thick G Y) (i : X ⟶ Y) (p : Y ⟶ X) (e : i ≫ p = 𝟙 X) : Thick G X
  | extension {X Y Z} (a : Thick G X) (b : Thick G Z)
      (i : X ⟶ Y) (p : Y ⟶ Z) (e : T.triangle i p) : Thick G Y

structure Central where
  η : 𝟭 C ⟶ 𝟭 C
  stable : ∀ n X, η.app ((T.shift n).obj X) = (T.shift n).map (η.app X)

namespace Central
variable {T : Triangles C} (c : T.Central)

def value (X : C) : End X := c.η.app X

theorem comm (f : X ⟶ Y) : f ≫ c.value Y = c.value X ≫ f := c.η.naturality f

theorem natural (f : X ⟶ Y) (n : ℕ) :
    f ≫ (c.value Y ^ n) = (c.value X ^ n) ≫ f := by
  induction n with
  | zero => simp [End.one_def]
  | succ n ih =>
    rw [pow_succ,pow_succ,End.mul_def,End.mul_def,← Category.assoc,c.comm,
      Category.assoc,ih,Category.assoc]

theorem shifted (X : C) (m : ℤ) (n : ℕ) :
    c.value ((T.shift m).obj X) ^ n = (T.shift m).map (c.value X ^ n) := by
  induction n with
  | zero => simp [End.one_def]
  | succ n ih =>
    rw [pow_succ,pow_succ,End.mul_def,End.mul_def,Functor.map_comp,ih]
    exact congrArg (fun f => f ≫ (T.shift m).map (c.value X ^ n)) (c.stable m X)

#print axioms natural
#print axioms shifted
end Central
end Triangles
end HigherReconstruction.GeneratorAction
end
