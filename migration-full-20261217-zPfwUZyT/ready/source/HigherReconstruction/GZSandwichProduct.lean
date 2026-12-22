
import HigherReconstruction.GZSandwichRows
import HigherReconstruction.GZLiteralAtoms
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Literal
open CompletedFiltration CompletedQuotient CompletedGinzburg PCTensor
open CompletedPathProduct (sumCuts sumCuts_congr sumCuts_mul_left)
open scoped BigOperators Classical
universe u
variable {k I J L : Type u} [Field k] [Fintype L] {q : GradedQuiver I J}

omit [Fintype L] in
theorem full_prod (x y : q.Path → k) (v : I) (s : List J) :
    full q (prod x y) v s = CompletedPathProduct.mul q (full q x) (full q y) v s := by
  by_cases h : q.Composable v s
  · rw [full,dif_pos h]; rfl
  · rw [full,dif_neg h]
    symm
    apply CompletedPathProduct.mul_valid q _ _ v s h
    all_goals intro w r hr; exact dif_neg hr

def factor (i : L) (x y : q.Path → k) (c : Sandwich q L) : k :=
  if c.2.1 = i then x c.1 * y c.2.2 else 0

theorem factor_cut (rel : L → q.Path → k) (i : L) (x y : q.Path → k) (v : I)
    (pre mid post : List J) :
    (∑ ℓ, cutEval rel (factor i x y) v pre mid post ℓ) =
      full q x v pre * (full q (rel i) (finish q v pre) mid *
        full q y (finish q (finish q v pre) mid) post) := by
  classical
  rw [Finset.sum_eq_single i]
  · by_cases hp : q.Composable v pre
    · by_cases hs : q.Composable (finish q (finish q v pre) mid) post
      · simp only [cutEval,dif_pos hp,dif_pos hs,factor,if_true]
        unfold full
        simp only [dif_pos hp,dif_pos hs]
        ring
      · simp [cutEval,full,hp,hs]
    · simp [cutEval,full,hp]
  · intro j _ hj
    by_cases hp : q.Composable v pre <;>
      by_cases hs : q.Composable (finish q (finish q v pre) mid) post <;>
        simp [cutEval,factor,hp,hs,hj]
  · simp

theorem sandwich_factor (rel : L → q.Path → k) (i : L) (x y : q.Path → k) :
    RowFinite.act (sandwichRows rel) (factor i x y) = prod x (prod (rel i) y) := by
  funext p
  rw [sandwich_coeff]
  change _ = CompletedPathProduct.mul q (full q x) (full q (prod (rel i) y)) p.start p.arrows
  have H : full q (prod (rel i) y) = CompletedPathProduct.mul q (full q (rel i)) (full q y) :=
    funext fun v => funext fun w => full_prod (rel i) y v w
  rw [H,CompletedPathProduct.mul]
  apply sumCuts_congr
  intro pre tail _
  change _ = full q x p.start pre * sumCuts (fun m r => full q (rel i) (finish q p.start pre) m *
    full q y (finish q (finish q p.start pre) m) r) tail
  rw [← sumCuts_mul_left]
  apply sumCuts_congr
  intro mid post _
  exact factor_cut rel i x y _ _ _ _

#print axioms sandwich_factor
end HigherReconstruction.PCDual.GZ.Literal

