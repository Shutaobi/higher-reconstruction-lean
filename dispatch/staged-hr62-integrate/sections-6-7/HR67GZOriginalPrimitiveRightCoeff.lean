import HigherReconstruction.HR67GZOriginalTimeVertexGate

/-! The right half of the actual primitive projection on native path
coefficients. This distinguishes a two-sided vertex corner from a
mere start-selector when transporting an external time generator. -/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Literal

open CompletedQuotient CompletedGinzburg
open CompletedPathProduct (sumCuts sumCuts_only_last)
open scoped Classical

universe u
variable {k I J : Type u} [Field k] {q : GradedQuiver I J}

theorem originalCoefficientVertex_right (j : I) (x : q.Path → k) (p : q.Path) :
    prod x (atom (q:=q) j []) p =
      if finish q p.start p.arrows = j then x p else 0 := by
  change sumCuts (fun l r => full q x p.start l *
    full q (atom j []) (finish q p.start l) r) p.arrows = _
  rw [sumCuts_only_last]
  · have h : full q x p.start p.arrows = x p := by
      unfold full
      exact dif_pos p.valid
    rw [h, atom_full _ _ (show q.Composable j [] from trivial)]
    by_cases h' : finish q p.start p.arrows = j
    · simp [h']
    · simp [h']
  · intro l r h
    rw [atom_full _ _ (show q.Composable j [] from trivial),
      if_neg (fun hr => h hr.2), mul_zero]

theorem originalCoefficientVertex_between (i j : I) (x : q.Path → k) (p : q.Path) :
    prod (atom (q:=q) i []) (prod x (atom j [])) p =
      if p.start = i ∧ finish q p.start p.arrows = j then x p else 0 := by
  rw [originalCoefficientVertex_left, originalCoefficientVertex_right]
  by_cases hi : p.start = i
  · simp [hi]
  · simp [hi]

#print axioms originalCoefficientVertex_right
#print axioms originalCoefficientVertex_between
end HigherReconstruction.PCDual.GZ.Literal
end
