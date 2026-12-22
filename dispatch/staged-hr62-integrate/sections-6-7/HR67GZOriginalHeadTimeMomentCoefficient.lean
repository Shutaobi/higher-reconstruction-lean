import HigherReconstruction.HR67GZOriginalHeadTimeRewriteTerm
import HigherReconstruction.HR67GZOriginalTimeVertexGate

/-! On the chosen ordered path a a*, the actual original moment row
has coefficient one. The reversed summands do not contribute even
when a is a loop at the marked vertex. -/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Literal
open CompletedQuotient
open scoped Classical BigOperators
universe u
variable {k I J : Type u} [Field k] [Fintype J] (q : GradedQuiver I J)

theorem originalHeadMomentPath_bracket (e : I) (a : J) (ha : q.src a = e) :
    bracket q k Finset.univ e (originalHeadMomentPath q e a ha) = 1 := by
  rw [originalTime_bracket_as_words, Finset.sum_apply]
  rw [Finset.sum_eq_single a]
  · simp [originalTimeTerm, originalHeadMomentPath, atom, ha, original, reverse]
  · intro b _ hba
    have hn : [original (I:=I) a, reverse a] ≠ [original b, reverse b] := by
      intro h
      have he : a = b := Sum.inl.inj (Sum.inl.inj (List.cons.inj h).1)
      exact hba he.symm
    have hr : [original (I:=I) a, reverse a] ≠ [reverse b, original b] := by
      intro h
      have he : (Sum.inl a : J ⊕ J) = Sum.inr b := Sum.inl.inj (List.cons.inj h).1
      cases he
    simp [originalTimeTerm, originalHeadMomentPath, atom, hn, hr]
  · simp

#print axioms originalHeadMomentPath_bracket
end HigherReconstruction.PCDual.GZ.Literal
end
