import Mathlib.CategoryTheory.Triangulated.TStructure.Basic
import Mathlib.CategoryTheory.Functor.FullyFaithful

/-! The middle of an actual distinguished triangle with both end
objects in the two zero halves is in those same halves. This keeps
the given triangle and involves no replacement of either morphism. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated CategoryTheory.Triangulated
universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
variable [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

private theorem zero_from_minus_one (t : TStructure C) {X Y : C}
    (hX : t.le (-1) X) (hY : t.ge 0 Y) (f : X ⟶ Y) : f = 0 := by
  apply (shiftFunctor C (-1 : ℤ)).map_injective
  rw [Functor.map_zero]
  exact t.zero' _ (t.le_shift (-1) (-1) 0 (by decide) X hX)
    (t.ge_shift 0 (-1) 1 (by decide) Y hY)

private theorem le_zero_of_right_tests (t : TStructure C) (X : C)
    (test : ∀ (Y : C), t.ge 1 Y → ∀ f : X ⟶ Y, f = 0) : t.le 0 X := by
  obtain ⟨L, R, hL, hR, f, g, d, h⟩ := t.exists_triangle_zero_one X
  let T := Triangle.mk f g d
  have hT : T ∈ distTriang C := h
  have hg : T.mor₂ ≫ (𝟙 R) = 0 := by
    change g ≫ 𝟙 R = 0
    rw [Category.comp_id, test R hR g]
  obtain ⟨k, hk⟩ := T.yoneda_exact₃ hT (𝟙 R) hg
  have hLs : t.le (-1) (L⟦(1 : ℤ)⟧) := t.le_shift 0 1 (-1) (by decide) L hL
  have hk0 : k = 0 :=
    t.zero' k (t.le_monotone (by decide : (-1 : ℤ) ≤ 0) _ hLs) hR
  have hR0 : IsZero T.obj₃ := by
    rw [IsZero.iff_id_eq_zero]
    change (𝟙 R : R ⟶ R) = 0
    rw [hk, hk0, comp_zero]
  letI : IsIso f := (T.isZero₃_iff_isIso₁ hT).1 hR0
  exact (t.le 0).prop_of_iso (asIso f) hL

private theorem ge_zero_of_left_tests (t : TStructure C) (X : C)
    (test : ∀ (L : C), t.le (-1) L → ∀ f : L ⟶ X, f = 0) : t.ge 0 X := by
  obtain ⟨L, R, hL, hR, f, g, d, h⟩ := t.exists_triangle X (-1) 0 (by decide)
  let T := Triangle.mk f g d
  have hT : T ∈ distTriang C := h
  have hf : (𝟙 (L⟦(1 : ℤ)⟧)) ≫ (shiftFunctor C (1 : ℤ)).map T.mor₁ = 0 := by
    change (𝟙 (L⟦(1 : ℤ)⟧)) ≫ (shiftFunctor C (1 : ℤ)).map f = 0
    rw [Category.id_comp, test L hL f, Functor.map_zero]
  obtain ⟨k, hk⟩ := T.coyoneda_exact₁ hT (𝟙 (L⟦(1 : ℤ)⟧)) hf
  have hLs : t.le (-2) (L⟦(1 : ℤ)⟧) := t.le_shift (-1) 1 (-2) (by decide) L hL
  have hk0 : k = 0 :=
    zero_from_minus_one t (t.le_monotone (by decide : (-2 : ℤ) ≤ -1) _ hLs) hR k
  have hId : 𝟙 (L⟦(1 : ℤ)⟧) = 0 := by rw [hk, hk0, zero_comp]
  have hL0 : IsZero T.obj₁ := by
    rw [IsZero.iff_id_eq_zero]
    change (𝟙 L : L ⟶ L) = 0
    apply (shiftFunctor C (1 : ℤ)).map_injective
    calc
      _ = 𝟙 (L⟦(1 : ℤ)⟧) := (shiftFunctor C (1 : ℤ)).map_id L
      _ = 0 := hId
      _ = _ := (Functor.map_zero (shiftFunctor C (1 : ℤ)) L L).symm
  letI : IsIso g := (T.isZero₁_iff_isIso₂ hT).1 hL0
  exact (t.ge 0).prop_of_iso (asIso g).symm hR

theorem sameTStructure_triangle_middle_zero_bounds (t : TStructure C) (T : Triangle C)
    (hT : T ∈ distTriang C)
    (h1 : t.le 0 T.obj₁ ∧ t.ge 0 T.obj₁)
    (h3 : t.le 0 T.obj₃ ∧ t.ge 0 T.obj₃) :
    t.le 0 T.obj₂ ∧ t.ge 0 T.obj₂ := by
  constructor
  · apply le_zero_of_right_tests t
    intro Y hY f
    have hf : T.mor₁ ≫ f = 0 := t.zero' _ h1.1 hY
    obtain ⟨g, hg⟩ := T.yoneda_exact₂ hT f hf
    have hg0 : g = 0 := t.zero' g h3.1 hY
    rw [hg, hg0, comp_zero]
  · apply ge_zero_of_left_tests t
    intro L hL f
    have hf : f ≫ T.mor₂ = 0 := zero_from_minus_one t hL h3.2 _
    obtain ⟨g, hg⟩ := T.coyoneda_exact₂ hT f hf
    have hg0 : g = 0 := zero_from_minus_one t hL h1.2 g
    rw [hg, hg0, zero_comp]

#print axioms sameTStructure_triangle_middle_zero_bounds
end HigherReconstruction.D5ActualAffine
end
