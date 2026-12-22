import HigherReconstruction.HR67GZOriginalHeadTimeRewriteTerm
import HigherReconstruction.HR67GZOriginalTimeVertexGate

/-! The reversed term of the original **time** moment row, not the
differential of a reverse generator. The input is the same h·t_e and
the output has its sole h at the same initial marked vertex. -/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Literal
open CompletedQuotient
open scoped Classical BigOperators
universe u
variable {k I J : Type u} [Field k] (q : GradedQuiver I J)

def originalHeadReversedMomentPath (e : I) (a : J) (ha : q.dst a = e) : (gamma q).Path :=
  ⟨e, [reverse a, original a], ⟨ha, rfl, trivial⟩⟩

def originalHeadTimeReversedRewriteTerm (e : I) (a : J) (ha : q.dst a = e) :
    (gamma q).Term e k
      (originalHeadInsertedH (gamma q) e (originalHeadReversedMomentPath q e a ha) rfl) where
  input := originalHeadInsertedH (gamma q) e (originalHeadTimePath q e) rfl
  scalar := 1
  rewrite := {
    left := [], right := [], a := time e, middle := [reverse a], b := original a
    start := rfl, before := rfl, after := rfl, ending := ha
    beginning := ⟨reverse a, [], rfl, ha⟩
    ddeg := rfl }
  sameH := (originalHeadInsertedH_count _ _ _ _).trans (originalHeadInsertedH_count _ _ _ _).symm

theorem originalHeadTimeReversedRewriteTerm_eval (e : I) (a : J) (ha : q.dst a = e) :
    (gamma q).evalRow e (Pi.single (originalHeadInsertedH (gamma q) e (originalHeadTimePath q e) rfl) (1 : k))
      [originalHeadTimeReversedRewriteTerm (k:=k) q e a ha] = 1 := by
  simp only [GradedQuiver.evalRow, originalHeadTimeReversedRewriteTerm, Pi.single_eq_same, one_mul, add_zero]

private theorem originalHeadReversedOrder_ne (a b : J) :
    [reverse (I:=I) a, original a] ≠ [original b, reverse b] := by
  intro h
  have he : (Sum.inr a : J ⊕ J) = Sum.inl b := Sum.inl.inj (List.cons.inj h).1
  cases he

theorem originalHeadReversedMomentPath_bracket [Fintype J] (e : I) (a : J)
    (ha : q.dst a = e) : bracket q k Finset.univ e (originalHeadReversedMomentPath q e a ha) = -1 := by
  rw [originalTime_bracket_support_value, Finset.sum_eq_single a]
  · simp [originalHeadReversedMomentPath, ha, originalHeadReversedOrder_ne (I:=I) a a]
  · intro b _ hba
    have hn : [reverse (I:=I) a, original a] ≠ [reverse b, original b] := by
      intro h
      have he : a = b := Sum.inr.inj (Sum.inl.inj (List.cons.inj h).1)
      exact hba he.symm
    simp [originalHeadReversedMomentPath, hn, originalHeadReversedOrder_ne (I:=I) a b]
  · simp

#print axioms originalHeadTimeReversedRewriteTerm
#print axioms originalHeadTimeReversedRewriteTerm_eval
#print axioms originalHeadReversedMomentPath_bracket
end HigherReconstruction.PCDual.GZ.Literal
end
