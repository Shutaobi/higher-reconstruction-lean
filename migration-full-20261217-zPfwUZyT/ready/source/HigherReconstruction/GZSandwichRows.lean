
import HigherReconstruction.GZLiteralMask
import HigherReconstruction.GZRowFiniteTranspose

noncomputable section
namespace HigherReconstruction.PCDual.GZ.Literal
open CompletedFiltration CompletedQuotient CompletedGinzburg PCTensor
open CompletedPathProduct (sumCuts)
open scoped BigOperators Classical
universe u
variable {k I J L : Type u} [Field k] [Fintype L] {q : GradedQuiver I J}

/-- Coefficients before imposing the relation: prefixes and suffixes are actual paths. -/
abbrev Sandwich (q : GradedQuiver I J) (L : Type u) := q.Path × L × q.Path

def cutRow (rel : L → q.Path → k) (v : I) (pre mid post : List J) (i : L) :
    Sandwich q L →₀ k :=
  if hp : q.Composable v pre then
    if hs : q.Composable (finish q (finish q v pre) mid) post then
      Finsupp.single (⟨v,pre,hp⟩,i,⟨_,post,hs⟩) (full q (rel i) (finish q v pre) mid)
    else 0
  else 0

/-- Every coefficient is a finite sum over ternary cuts and the finite set of homogeneous relations. -/
def sandwichRows (rel : L → q.Path → k) (p : q.Path) : Sandwich q L →₀ k :=
  sumCuts (fun pre tail => sumCuts (fun mid post => ∑ i, cutRow rel p.start pre mid post i) tail) p.arrows

def cutEval (rel : L → q.Path → k) (x : Sandwich q L → k)
    (v : I) (pre mid post : List J) (i : L) : k :=
  if hp : q.Composable v pre then
    if hs : q.Composable (finish q (finish q v pre) mid) post then
      full q (rel i) (finish q v pre) mid * x (⟨v,pre,hp⟩,i,⟨_,post,hs⟩)
    else 0
  else 0

omit [Fintype L] in
theorem eval_cut (rel : L → q.Path → k) (x : Sandwich q L → k) (v : I)
    (pre mid post : List J) (i : L) :
    RowFinite.pair x (cutRow rel v pre mid post i) = cutEval rel x v pre mid post i := by
  by_cases hp : q.Composable v pre
  · by_cases hs : q.Composable (finish q (finish q v pre) mid) post
    · simp [cutRow,cutEval,hp,hs,RowFinite.pair_single]
    · simp [cutRow,cutEval,hp,hs]
  · simp [cutRow,cutEval,hp]

theorem map_cuts {A M N : Type u} [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
    (f : M →ₗ[k] N) (g : List A → List A → M) (s : List A) :
    f (sumCuts g s) = sumCuts (fun l r => f (g l r)) s := by
  induction s generalizing g with
  | nil => rfl
  | cons a s ih => rw [sumCuts,map_add,ih]; rfl

theorem sandwich_coeff (rel : L → q.Path → k) (x : Sandwich q L → k) (p : q.Path) :
    RowFinite.act (sandwichRows rel) x p =
      sumCuts (fun pre tail => sumCuts
        (fun mid post => ∑ i, cutEval rel x p.start pre mid post i) tail) p.arrows := by
  unfold RowFinite.act sandwichRows
  simp only [map_cuts,map_sum,eval_cut]

#print axioms sandwich_coeff
end HigherReconstruction.PCDual.GZ.Literal

