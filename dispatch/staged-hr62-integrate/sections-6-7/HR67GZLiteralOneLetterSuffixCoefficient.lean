import HigherReconstruction.HR67GZUniquePrefixCutSum
import HigherReconstruction.GZLiteralAtoms

/-! The original path product with one letter on the right. The only
possible contribution uses the literal cut immediately before that letter.
The source label of that letter is the actual finish of the prefix. -/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Literal

open CompletedGinzburg CompletedQuotient
open CompletedPathProduct (sumCuts sumCuts_only_prefixLength)
open scoped Classical

universe u
variable {k I J : Type u} [Field k] {q : GradedQuiver I J}

def originalAppendMarkedLetter (p : q.Path) (a : J)
    (h : finish q p.start p.arrows = q.src a) : q.Path :=
  ⟨p.start, p.arrows ++ [a],
    (composable_append q p.start p.arrows [a]).mpr ⟨p.valid, h.symm, trivial⟩⟩

private theorem cutBeforeFinalLetter (l : List J) (a : J) :
    (l ++ [a]).take l.length = l ∧ (l ++ [a]).drop l.length = [a] := by
  induction l with
  | nil => exact ⟨rfl, rfl⟩
  | cons b l ih => exact ⟨congrArg (List.cons b) ih.1, ih.2⟩

theorem originalLiteralSuffix_atom_coeff
    (x : q.Path → k) (a b : J) (p : q.Path)
    (h : finish q p.start p.arrows = q.src b) :
    prod x (atom (q:=q) (q.src a) [a]) (originalAppendMarkedLetter p b h) =
      if a = b then x p else 0 := by
  let f : List J → List J → k := fun l r =>
    full q x p.start l * full q (atom (q:=q) (q.src a) [a]) (finish q p.start l) r
  have ha : q.Composable (q.src a) [a] := ⟨rfl, trivial⟩
  have hoff (l r : List J) (hlr : l ++ r = p.arrows ++ [b])
      (hn : l.length ≠ p.arrows.length) : f l r = 0 := by
    have hne : r ≠ [a] := by
      intro hr
      have he := congrArg List.length hlr
      simp only [hr, List.length_append, List.length_cons, List.length_nil] at he
      exact hn (by omega)
    change full q x p.start l * full q (atom (q:=q) (q.src a) [a]) (finish q p.start l) r = 0
    rw [atom_full _ _ ha, if_neg (fun h' => hne h'.2), mul_zero]
  have hn : p.arrows.length ≤ (p.arrows ++ [b]).length := by simp
  have hx : full q x p.start p.arrows = x p := by
    unfold full
    exact dif_pos p.valid
  calc
    _ = sumCuts f (p.arrows ++ [b]) := rfl
    _ = f ((p.arrows ++ [b]).take p.arrows.length)
        ((p.arrows ++ [b]).drop p.arrows.length) :=
      sumCuts_only_prefixLength p.arrows.length (p.arrows ++ [b]) f hn hoff
    _ = f p.arrows [b] := by
      rw [(cutBeforeFinalLetter p.arrows b).1, (cutBeforeFinalLetter p.arrows b).2]
    _ = _ := by
      change full q x p.start p.arrows *
        full q (atom (q:=q) (q.src a) [a]) (finish q p.start p.arrows) [b] = _
      rw [hx, atom_full _ _ ha]
      by_cases hab : a = b
      · subst b
        rw [if_pos ⟨h, rfl⟩, mul_one, if_pos rfl]
      · rw [if_neg (fun h' => hab ((List.cons.inj h'.2).1.symm)), mul_zero, if_neg hab]

#print axioms originalAppendMarkedLetter
#print axioms originalLiteralSuffix_atom_coeff
end HigherReconstruction.PCDual.GZ.Literal
end
