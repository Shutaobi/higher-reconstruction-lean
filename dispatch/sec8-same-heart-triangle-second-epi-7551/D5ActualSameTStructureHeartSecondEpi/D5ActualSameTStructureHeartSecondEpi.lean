import Mathlib.CategoryTheory.Triangulated.TStructure.Basic
import Mathlib.CategoryTheory.Functor.FullyFaithful

/-! Cancellation for the second leg of a distinguished triangle
of objects of one t-heart. The fully faithful inclusion is actual
input and its image lies in the same supplied t-structure. The
epimorphism is in that source category, never in the triangulated
ambient category. This constructs no category or preferred object. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated CategoryTheory.Triangulated
universe u v u' v'

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
variable [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
variable {H : Type u'} [Category.{v'} H]

theorem epi_of_same_t_heart_triangle_second
    (t : TStructure C) (J : H ⥤ C) (hJ : J.FullyFaithful)
    (bound : ∀ Z : H, t.le 0 (J.obj Z) ∧ t.ge 0 (J.obj Z))
    {A B D : H} (i : A ⟶ B) (q : B ⟶ D)
    (δ : J.obj D ⟶ (J.obj A)⟦(1 : ℤ)⟧)
    (hTriangle : Triangle.mk (J.map i) (J.map q) δ ∈ distTriang C) :
    Epi q := by
  constructor
  intro Z f g same
  apply hJ.map_injective
  have hz : J.map q ≫ (J.map f - J.map g) = 0 := by
    rw [Preadditive.comp_sub, ← J.map_comp, ← J.map_comp, same, sub_self]
  let T := Triangle.mk (J.map i) (J.map q) δ
  have hT : T ∈ distTriang C := hTriangle
  obtain ⟨k, hk⟩ := T.yoneda_exact₃ hT (J.map f - J.map g) hz
  have hk₀ : k = 0 := by
    apply (shiftFunctor C (-1 : ℤ)).map_injective
    rw [Functor.map_zero]
    have left : t.le 0 (((J.obj A)⟦(1 : ℤ)⟧)⟦(-1 : ℤ)⟧) :=
      t.le_shift (-1) (-1) 0 (by decide) _
        (t.le_shift 0 1 (-1) (by decide) _ (bound A).1)
    have right : t.ge 1 ((J.obj Z)⟦(-1 : ℤ)⟧) :=
      t.ge_shift 0 (-1) 1 (by decide) _ (bound Z).2
    exact t.zero' ((shiftFunctor C (-1 : ℤ)).map k) left right
  apply sub_eq_zero.mp
  change J.map f - J.map g = 0
  calc
    _ = δ ≫ k := hk
    _ = 0 := by rw [hk₀, comp_zero]

#print axioms epi_of_same_t_heart_triangle_second
end HigherReconstruction.D5ActualAffine
end
