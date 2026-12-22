import HigherReconstruction.GZLiteralAtoms

/-! A lower word-length bound for the original literal path
product, including arrays supported in many different lengths. -/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Literal
open CompletedQuotient CompletedGinzburg
open CompletedPathProduct (sumCuts_congr sumCuts_zero)
open scoped Classical
universe u
variable {k I J : Type u} [Field k] {q : GradedQuiver I J}

def OriginalLengthFloor (n : ℕ) (x : q.Path → k) : Prop :=
  ∀ p, p.arrows.length < n → x p = 0

private theorem originalLengthFloor_full {n : ℕ} {x : q.Path → k}
    (hx : OriginalLengthFloor n x) (v : I) (w : List J) (hw : w.length < n) :
    full q x v w = 0 := by
  unfold full
  split
  · exact hx _ hw
  · rfl

theorem originalLengthFloor_atom (v : I) (w : List J) :
    OriginalLengthFloor w.length (atom (k:=k) (q:=q) v w) := by
  intro p hp
  have hw : p.arrows ≠ w := fun h => (ne_of_lt hp) (congrArg List.length h)
  simp [atom, hw]

theorem originalLengthFloor_prod {n m : ℕ} {x y : q.Path → k}
    (hx : OriginalLengthFloor n x) (hy : OriginalLengthFloor m y) :
    OriginalLengthFloor (n + m) (prod x y) := by
  intro p hp
  unfold prod CompletedPathProduct.mul
  rw [sumCuts_congr (g:=fun _ _ => 0) p.arrows, sumCuts_zero]
  intro l w h
  by_cases hl : l.length < n
  · rw [originalLengthFloor_full hx p.start l hl, zero_mul]
  · have hlen := congrArg List.length h
    rw [List.length_append] at hlen
    have hw : w.length < m := by omega
    rw [originalLengthFloor_full hy (finish q p.start l) w hw, mul_zero]

#print axioms originalLengthFloor_atom
#print axioms originalLengthFloor_prod
end HigherReconstruction.PCDual.GZ.Literal
end
