import HigherReconstruction.QDCuts
import HigherReconstruction.QDGate

/-!
# The dual basis description of a completed graded path algebra

These are coordinates on the *original* quiver algebra only. They
do not assume completed h-word deletion, an arrow rewrite calculus
on the enlarged quiver, or any contraction. The internal differential
is any continuous dg differential on these graded path coordinates.
-/
noncomputable section
namespace HigherReconstruction.PCDual.Path
open HigherReconstruction.CompletedFiltration
open HigherReconstruction.CompletedQuotient
open HigherReconstruction.CompletedGinzburg (finish finish_append composable_append)
open HigherReconstruction.CompletedPathProduct (sumCuts sumCuts_congr sumCuts_zero
  sumCuts_only_first sumCuts_only_last wordDegree degree_append)
open scoped TensorProduct Classical
universe u
variable {k : Type u} [Field k] {V W X : Type u}
  [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W]
  [AddCommGroup X] [Module k X]
  {A : Discrete k V} {D : Pointed A}
  {I J : Type u} (q : GradedQuiver I J) (e : I)


def atPath (b : Module.Basis q.Path k V) (v : I) (s : List J) : V :=
  if h : q.Composable v s then b ⟨v,s,h⟩ else 0

structure Model (D : Pointed A) where
  b : Module.Basis q.Path k V
  degree : ∀ p, b p ∈ A.C (-(wordDegree q p.arrows:ℤ))
  vertex : ∀ p, D.e (b p) = if p.start=e ∧ p.arrows=[] then 1 else 0
  split : ∀ p, D.p.f (b p) = sumCuts (fun l r =>
    atPath q b p.start l ⊗ₜ[k] atPath q b (finish q p.start l) r) p.arrows

namespace Model
variable {q e} (M : Model q e D)

abbrev t := atPath q M.b

theorem valid (v : I) (s : List J) (h : q.Composable v s) :
    M.t v s = M.b ⟨v,s,h⟩ := dif_pos h

theorem invalid (v : I) (s : List J) (h : ¬q.Composable v s) :
    M.t v s = 0 := dif_neg h

theorem t_grade (v : I) (s : List J) : M.t v s ∈ A.C (-(wordDegree q s:ℤ)) := by
  by_cases h : q.Composable v s
  · rw [M.valid v s h];exact M.degree ⟨v,s,h⟩
  · rw [M.invalid v s h];exact (A.C _).zero_mem

theorem t_vertex (v : I) (s : List J) : D.e (M.t v s) = if v=e ∧ s=[] then 1 else 0 := by
  by_cases h : q.Composable v s
  · rw [M.valid v s h];exact M.vertex _
  · have hn : s ≠ [] := by rintro rfl; exact h trivial
    rw [M.invalid v s h,map_zero,if_neg (fun he => hn he.2)]

theorem t_split (v : I) (s : List J) :
    D.p.f (M.t v s) = sumCuts (fun l r =>
      M.t v l ⊗ₜ[k] M.t (finish q v l) r) s := by
  by_cases h : q.Composable v s
  · rw [M.valid v s h];exact M.split _
  · rw [M.invalid v s h,map_zero]
    symm
    rw [sumCuts_congr (g:=fun _ _ => 0) s, sumCuts_zero]
    intro l r h₁
    by_cases hl : q.Composable v l
    · have hr : ¬q.Composable (finish q v l) r :=
        fun hr => h (h₁ ▸ (composable_append q v l r).mpr ⟨hl,hr⟩)
      rw [M.invalid _ _ hr,TensorProduct.tmul_zero]
    · rw [M.invalid _ _ hl,TensorProduct.zero_tmul]

theorem t_left (v : I) (s : List J) :
    D.ed.f (M.t v s) = if v=e then M.t v s else 0 := by
  change D.a.leftMap A (D.p.f (M.t v s)) = _
  rw [M.t_split,map_cuts,sumCuts_only_first]
  · rw [Closed.left_pure]
    change D.e (M.t v []) • M.t v s = _
    rw [M.t_vertex];by_cases h : v=e <;> simp [h]
  · intro l r hn
    rw [Closed.left_pure]
    change D.e (M.t v l) • _ = _
    rw [M.t_vertex,if_neg (fun h => hn h.2),zero_smul]

theorem t_right (v : I) (s : List J) :
    D.de.f (M.t v s) = if finish q v s=e then M.t v s else 0 := by
  change D.a.rightMap A (D.p.f (M.t v s)) = _
  rw [M.t_split,map_cuts,sumCuts_only_last]
  · rw [Closed.right_pure]
    change D.e (M.t (finish q v s) []) • M.t v s = _
    rw [M.t_vertex];by_cases h : finish q v s=e <;> simp [h]
  · intro l r hn
    rw [Closed.right_pure]
    change D.e (M.t (finish q v l) r) • _ = _
    rw [M.t_vertex,if_neg (fun h => hn h.2),zero_smul]

theorem t_both (v : I) (s : List J) :
    D.ede.f (M.t v s) = if v=e ∧ finish q v s=e then M.t v s else 0 := by
  change D.ed.f (D.de.f (M.t v s)) = _
  by_cases h : finish q v s=e
  · rw [M.t_right,if_pos h,M.t_left];simp only [h,and_true]
  · rw [M.t_right,if_neg h,map_zero,if_neg (fun g => h g.2)]

#print axioms t_split
#print axioms t_both
end Model
end HigherReconstruction.PCDual.Path

