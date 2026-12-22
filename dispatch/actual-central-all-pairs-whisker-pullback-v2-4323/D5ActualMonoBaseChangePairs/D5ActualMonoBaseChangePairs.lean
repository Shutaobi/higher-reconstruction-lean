import Mathlib.CategoryTheory.Limits.Shapes.Pullback.CommSq

/-! The literal pair pullbacks over a monomorphic scalar base change,
detected by both named face squares and the actual old pair square. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open CategoryTheory CategoryTheory.Limits
universe u v
variable {C : Type u} [Category.{v} C]
variable {X Y S B A₀ A₁ P N₀ N₁ N : C}
variable {p : X ⟶ S} {q : B ⟶ S} [Mono q] {π : Y ⟶ X} {s : Y ⟶ B}
variable {j₀ : A₀ ⟶ X} {j₁ : A₁ ⟶ X} {f : P ⟶ A₀} {g : P ⟶ A₁}
variable {n₀ : N₀ ⟶ Y} {n₁ : N₁ ⟶ Y} {u₀ : N₀ ⟶ A₀} {u₁ : N₁ ⟶ A₁}
variable {k : N ⟶ P} {a : N ⟶ N₀} {b : N ⟶ N₁}

theorem actualMonoBaseChange_pairs
    (global : IsPullback π s p q)
    (leftChart : IsPullback n₀ u₀ π j₀) (rightChart : IsPullback n₁ u₁ π j₁)
    (oldPair : IsPullback f g j₀ j₁)
    (leftFace : IsPullback k a f u₀) (rightFace : IsPullback k b g u₁) :
    IsPullback a b n₀ n₁ := by
  have overOld : (b ≫ n₁) ≫ π = (a ≫ n₀) ≫ π := by
    calc
      _ = (b ≫ u₁) ≫ j₁ := by simp only [Category.assoc, rightChart.w]
      _ = (k ≫ g) ≫ j₁ := by rw [rightFace.w]
      _ = (k ≫ f) ≫ j₀ := by rw [Category.assoc, Category.assoc, oldPair.w]
      _ = (a ≫ u₀) ≫ j₀ := by rw [leftFace.w]
      _ = _ := by simp only [Category.assoc, leftChart.w]
  have commute : b ≫ n₁ = a ≫ n₀ := by
    apply global.hom_ext overOld
    apply (cancel_mono q).mp
    calc
      ((b ≫ n₁) ≫ s) ≫ q = ((b ≫ n₁) ≫ π) ≫ p := by
        simpa only [Category.assoc] using congrArg (fun k : Y ⟶ S => (b ≫ n₁) ≫ k) global.w.symm
      _ = ((a ≫ n₀) ≫ π) ≫ p := congrArg (fun k => k ≫ p) overOld
      _ = ((a ≫ n₀) ≫ s) ≫ q := by
        simpa only [Category.assoc] using congrArg (fun k : Y ⟶ S => (a ≫ n₀) ≫ k) global.w
  have outer : IsPullback (b ≫ u₁) a j₁ (n₀ ≫ π) := by
    rw [← rightFace.w, leftChart.w]
    exact leftFace.paste_horiz oldPair.flip
  exact (outer.of_right commute rightChart.flip).flip

#print axioms actualMonoBaseChange_pairs
end HigherReconstruction.D5ActualAffine
end
