import HigherReconstruction.HHArityComparison

/-!
# Degree-by-degree and total-letter formulations give the same input

A weak equivalence of graded letter complexes is ordinarily stated degree by
degree. The direct sum of all suspended letters uses finite support, so the
input Quasi used to construct the contraction is equivalent to this local
version, with homogeneous lifts and primitives of specified degrees.
-/
namespace HigherReconstruction.HHArityCone.Word
open BarTriangular
noncomputable section
variable {k A B : Type*} [Field k] {g : A → ℤ} {gB : B → ℤ}
  {i : Letters k A →ₗ[k] Letters k B} {b : Letters k B →ₗ[k] Letters k B}

def Pure (g : A → ℤ) (p : ℤ) (x : Letters k A) : Prop :=
  ∀ a ∈ x.support, g a = p

structure GradedQuasi (g : A → ℤ) (gB : B → ℤ)
    (i : Letters k A →ₗ[k] Letters k B) (b : Letters k B →ₗ[k] Letters k B) : Prop where
  reflect : ∀ p (x : Letters k A) (y : Letters k B),
    Pure g p x → Pure gB (p-1) y → i x = b y → x = 0
  lift : ∀ p (z : Letters k B), Pure gB p z → b z = 0 →
    ∃ x y, Pure g p x ∧ Pure gB (p-1) y ∧ i x + b y = z

theorem pure_weight (g : A → ℤ) (p : ℤ) (x : Letters k A) : Pure g p (weight k g p x) := by
  intro a ha
  rw [Finsupp.mem_support_iff, weight_val] at ha
  by_contra hn
  exact ha (if_neg hn)

theorem weight_sum (g : A → ℤ) (x : Letters k A) :
    ∑ p ∈ x.support.image g, weight k g p x = x := by
  ext a
  rw [Finsupp.finset_sum_apply]
  simp only [weight_val, Finset.sum_ite_eq]
  split
  · rfl
  · rename_i h
    by_contra e
    exact h (Finset.mem_image_of_mem _ (Finsupp.mem_support_iff.mpr (Ne.symm e)))

theorem quasi_iff_graded (ig : Degree g gB 0 i) (bg : Degree gB gB 1 b) :
    Quasi i b ↔ GradedQuasi g gB i b := by
  constructor
  · intro q
    refine ⟨fun _ x y _ _ e => q.reflect x y e, ?_⟩
    intro p z hz hzc
    obtain ⟨x,y,e⟩ := q.lift z hzc
    refine ⟨weight k g p x, weight k gB (p-1) y, pure_weight _ _ _, pure_weight _ _ _, ?_⟩
    rw [ig.weight, bg.weight, sub_add_cancel, add_zero, ← map_add, e, weight_pure hz, if_pos rfl]
  · intro q
    constructor
    · intro x y h
      have hx (p : ℤ) : weight k g p x = 0 := by
        apply q.reflect p _ (weight k gB (p-1) y) (pure_weight _ _ _) (pure_weight _ _ _)
        rw [ig.weight, bg.weight, sub_add_cancel, add_zero, h]
      calc
        x = _ := (weight_sum g x).symm
        _ = 0 := Finset.sum_eq_zero fun p _ => hx p
    · intro z hz
      have ex (p : ℤ) : ∃ x y, i x + b y = weight k gB p z := by
        have e : b (weight k gB p z) = 0 := by rw [bg.weight, hz, map_zero]
        obtain ⟨x,y,_,_,h⟩ := q.lift p _ (pure_weight _ _ _) e
        exact ⟨x,y,h⟩
      choose x y he using ex
      refine ⟨∑ p ∈ z.support.image gB, x p, ∑ p ∈ z.support.image gB, y p, ?_⟩
      rw [map_sum, map_sum, ← Finset.sum_add_distrib]
      simp_rw [he]
      exact weight_sum gB z

end
end HigherReconstruction.HHArityCone.Word

namespace HigherReconstruction.HHArityCone.Transition
open BarTriangular HHBarMap
variable {k A B R V : Type*} [Field k] [Ring R] [Algebra k R]
  [AddCommGroup V] [Module k V] {M : Model k A R} {N : Model k B R}
  (t : Transition M N) (D : Actions k R V)

theorem bijective_of_graded (minimal : M.d₁ = 0)
    (qi : Word.GradedQuasi M.g N.g (unary t.f) N.d₁) (p : ℤ) :
    Function.Bijective ((t.pullback D).onH p) :=
  t.bijective D minimal ((Word.quasi_iff_graded t.iGrade (unary_grade N)).mpr qi) p

end HigherReconstruction.HHArityCone.Transition
