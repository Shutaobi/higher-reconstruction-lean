import HigherReconstruction.HR67GZOriginalFirstSuffix

/-! Taking one literal first-letter suffix lowers the arbitrary
word-length cutoff by one. This is on the full original path product. -/

noncomputable section
namespace HigherReconstruction.PCDual.GZ.Literal

open CompletedQuotient CompletedGinzburg
open scoped Classical

universe u
variable {k I J : Type u} [Field k] {q : GradedQuiver I J}

theorem originalFirstSuffix_floor_succ (n : ℕ) (x : q.Path → k)
    (hx : OriginalLengthFloor (n+1) x) (a : J) :
    OriginalLengthFloor n (originalFirstSuffix x a) := by
  intro p hp
  unfold originalFirstSuffix
  split
  · unfold full
    split
    · exact hx _ (by
        change (a :: p.arrows).length < n+1
        rw [List.length_cons]
        exact Nat.succ_lt_succ hp)
    · rfl
  · rfl

#print axioms originalFirstSuffix_floor_succ
end HigherReconstruction.PCDual.GZ.Literal
end
