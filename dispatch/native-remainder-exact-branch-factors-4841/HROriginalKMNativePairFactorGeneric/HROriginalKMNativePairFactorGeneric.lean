import HROriginalKMClosedFibrePairTestOver

/-! Exact factorization through two already existing Cartesian
restriction squares. Abstract only the arrows to keep the native
affine tensor carriers from being unfolded by elaboration. -/
open CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.HROriginalKMNativePairFactorGeneric
universe u v
variable {C : Type u} [Category.{v} C]

theorem twoCartesianPairFactor
    {P N L R A B M X W : C}
    {p₀ : P ⟶ A} {p₁ : P ⟶ B} {j₀ : A ⟶ X} {j₁ : B ⟶ X}
    {l : N ⟶ L} {r : N ⟶ R} {i₀ : L ⟶ M} {i₁ : R ⟶ M}
    {m₀ : L ⟶ A} {m₁ : R ⟶ B} {f : M ⟶ X}
    (P₁ : IsPullback p₀ p₁ j₀ j₁) (N₁ : IsPullback l r i₀ i₁)
    (L₁ : IsPullback i₀ m₀ f j₀) (R₁ : IsPullback i₁ m₁ f j₁)
    (s : N ⟶ P) (s₀ : s ≫ p₀ = l ≫ m₀) (s₁ : s ≫ p₁ = r ≫ m₁)
    (t : W ⟶ M) (q : W ⟶ P) (h : t ≫ f = q ≫ p₀ ≫ j₀) :
    ∃ z : W ⟶ N, q = z ≫ s := by
  let a := q ≫ p₀
  let b := q ≫ p₁
  have ha : t ≫ f = a ≫ j₀ := h.trans (Category.assoc q p₀ j₀).symm
  have hb : t ≫ f = b ≫ j₁ :=
    h.trans ((congrArg (fun g : P ⟶ X => q ≫ g) P₁.w).trans (Category.assoc q p₁ j₁).symm)
  let v₀ := L₁.lift t a ha
  let v₁ := R₁.lift t b hb
  have hv : v₀ ≫ i₀ = v₁ ≫ i₁ := (L₁.lift_fst t a ha).trans (R₁.lift_fst t b hb).symm
  let z := N₁.lift v₀ v₁ hv
  refine ⟨z,P₁.hom_ext ?_ ?_⟩
  · calc
      q ≫ p₀ = v₀ ≫ m₀ := (L₁.lift_snd t a ha).symm
      _ = (z ≫ l) ≫ m₀ := congrArg (fun e => e ≫ m₀) (N₁.lift_fst v₀ v₁ hv).symm
      _ = (z ≫ s) ≫ p₀ := by simp only [Category.assoc,s₀]
  · calc
      q ≫ p₁ = v₁ ≫ m₁ := (R₁.lift_snd t b hb).symm
      _ = (z ≫ r) ≫ m₁ := congrArg (fun e => e ≫ m₁) (N₁.lift_snd v₀ v₁ hv).symm
      _ = (z ≫ s) ≫ p₁ := by simp only [Category.assoc,s₁]

theorem oneCartesianPairFactor
    {P L A B M X W : C}
    {p₀ : P ⟶ A} {p₁ : P ⟶ B} {j₀ : A ⟶ X} {j₁ : B ⟶ X} [Mono j₁]
    {i : L ⟶ M} {m : L ⟶ A} {f : M ⟶ X}
    (P₁ : IsPullback p₀ p₁ j₀ j₁) (L₁ : IsPullback i m f j₀)
    (s : L ⟶ P) (s₀ : s ≫ p₀ = m)
    (t : W ⟶ M) (q : W ⟶ P) (h : t ≫ f = q ≫ p₀ ≫ j₀) :
    ∃ z : W ⟶ L, q = z ≫ s := by
  let a := q ≫ p₀
  have ha : t ≫ f = a ≫ j₀ := h.trans (Category.assoc q p₀ j₀).symm
  let z := L₁.lift t a ha
  have h₀ : q ≫ p₀ = (z ≫ s) ≫ p₀ := by
    rw [Category.assoc,s₀,L₁.lift_snd t a ha]
  refine ⟨z,P₁.hom_ext h₀ ?_⟩
  apply (cancel_mono j₁).mp
  calc
    (q ≫ p₁) ≫ j₁ = (q ≫ p₀) ≫ j₀ := by simp only [Category.assoc,P₁.w]
    _ = ((z ≫ s) ≫ p₀) ≫ j₀ := congrArg (fun e => e ≫ j₀) h₀
    _ = ((z ≫ s) ≫ p₁) ≫ j₁ := by
      simp only [Category.assoc]
      exact congrArg (fun e : P ⟶ X => z ≫ s ≫ e) P₁.w

#print axioms twoCartesianPairFactor
#print axioms oneCartesianPairFactor
end HigherReconstruction.HROriginalKMNativePairFactorGeneric
