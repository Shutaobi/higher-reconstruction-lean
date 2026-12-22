import HigherReconstruction.HR67GZOriginalNativeHeadTimeFiniteSum

/-! Vary the left projected test of the same actual one-h block.
The input remains h·t_none throughout the finite moment read. -/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Literal
open CompletedFiltration CompletedQuotient CompletedGinzburg PCTensor
open scoped Classical TensorProduct BigOperators
universe u

section General
variable {k I J : Type u} [Field k] {q : GradedQuiver I J}
variable (E : CoefficientDifferential (k:=k) q) (e : I)

def originalNativeOneHSplitTest (l r : q.Path) :
    (((E.differential.algebra e).pointed.corners.pieces).word 1).V :=
  let D := (E.differential.algebra e).pointed
  D.l.proj.f (test k I J q l) ⊗ₜ[k] D.r.proj.f (test k I J q r)

theorem originalNativeOneHSplitTest_empty (r : q.Path) :
    originalNativeOneHSplitTest E e ⟨e, [], trivial⟩ r = originalNativeHeadHTest E e r := rfl

private theorem originalNativeOneHSplit_left_read (l : q.Path) :
    let D := (E.differential.algebra e).pointed
    D.eL.e (D.l.proj.f (test k I J q l)) =
      if l.start = e ∧ l.arrows = [] then 1 else 0 := by
  let D := (E.differential.algebra e).pointed
  change D.l.lift D.eL.e (test k I J q l) = _
  rw [D.lifted_eL]
  change chart.values (vertex (k:=k) (q:=q) e) l = _
  rw [vertex, LinearEquiv.apply_symm_apply]

theorem originalNativeHeadH_d_off_left_test
    (x : Dual k (Test k I J q)) (l r : q.Path)
    (hl : ¬(l.start = e ∧ l.arrows = [])) :
    let D := (E.differential.algebra e).pointed
    D.bar.d (D.actualHeadHWord x) 1 (originalNativeOneHSplitTest E e l r) = 0 := by
  let D := (E.differential.algebra e).pointed
  change D.bar.d (D.actualHeadHWord x) 1 (originalNativeOneHSplitTest E e l r) = 0
  rw [D.actualHeadHWord_d_slot_one]
  change -(pairing D.eL.e (D.r.cut (E.discreteModel.pc.d x))
      (D.l.proj.f (test k I J q l) ⊗ₜ[k] D.r.proj.f (test k I J q r))) = 0
  rw [pairing_apply, originalNativeOneHSplit_left_read E e l, if_neg hl, zero_mul, neg_zero]

end General

variable {k J : Type} [Field k] [Fintype J] {q : GradedQuiver (Option Unit) J}

theorem originalNativeHeadTime_d_split_signed_sum
    (E : CoefficientDifferential (k:=k) (gamma q))
    (hMoment : ((E.differential.pc (none : Option Unit)).space.data.pc.d) (originalTotalPCTime E) =
      originalTotalPCMoment E)
    (l r : (gamma q).Path) (hr : r.start = none) :
    let D := (E.differential.algebra (none : Option Unit)).pointed
    let x := (E.differential.pathChart (none : Option Unit)).single none [time none]
    D.bar.d (D.actualHeadHWord x) 1 (originalNativeOneHSplitTest E none l r) =
      if l.start = none ∧ l.arrows = [] then
        ∑ a ∈ (Finset.univ : Finset J),
          ((if q.dst a = none ∧ r.arrows = [reverse a, original a] then (1 : k) else 0) -
           (if q.src a = none ∧ r.arrows = [original a, reverse a] then (1 : k) else 0))
      else 0 := by
  let D := (E.differential.algebra (none : Option Unit)).pointed
  let x := (E.differential.pathChart (none : Option Unit)).single none [time none]
  change D.bar.d (D.actualHeadHWord x) 1 (originalNativeOneHSplitTest E none l r) = _
  by_cases hl : l.start = none ∧ l.arrows = []
  · have hPath : l = (⟨none, [], trivial⟩ : (gamma q).Path) := by
      obtain ⟨hStart, hWords⟩ := hl
      rcases l with ⟨v,w,hv⟩
      change v = none at hStart
      change w = [] at hWords
      subst v
      subst w
      rfl
    have hTest : originalNativeOneHSplitTest E none l r = originalNativeHeadHTest E none r :=
      (congrArg (fun w => originalNativeOneHSplitTest E none w r) hPath).trans
        (originalNativeOneHSplitTest_empty E none r)
    rw [hTest, if_pos hl]
    exact originalNativeHeadTime_d_signed_sum E hMoment r hr
  · rw [if_neg hl]
    exact originalNativeHeadH_d_off_left_test E none x l r hl

theorem originalNativeHeadTime_d_split_off_moment
    (E : CoefficientDifferential (k:=k) (gamma q))
    (hMoment : ((E.differential.pc (none : Option Unit)).space.data.pc.d) (originalTotalPCTime E) =
      originalTotalPCMoment E)
    (l r : (gamma q).Path) (hr : r.start = none)
    (hOff : ∀ a : J,
      ¬(q.dst a = none ∧ r.arrows = [reverse a, original a]) ∧
      ¬(q.src a = none ∧ r.arrows = [original a, reverse a])) :
    let D := (E.differential.algebra (none : Option Unit)).pointed
    let x := (E.differential.pathChart (none : Option Unit)).single none [time none]
    D.bar.d (D.actualHeadHWord x) 1 (originalNativeOneHSplitTest E none l r) = 0 := by
  let D := (E.differential.algebra (none : Option Unit)).pointed
  let x := (E.differential.pathChart (none : Option Unit)).single none [time none]
  change D.bar.d (D.actualHeadHWord x) 1 (originalNativeOneHSplitTest E none l r) = 0
  rw [originalNativeHeadTime_d_split_signed_sum E hMoment l r hr]
  by_cases hl : l.start = none ∧ l.arrows = []
  · rw [if_pos hl]
    apply Finset.sum_eq_zero
    intro a _
    rw [if_neg (hOff a).1, if_neg (hOff a).2, sub_zero]
  · rw [if_neg hl]

#print axioms originalNativeOneHSplitTest_empty
#print axioms originalNativeHeadH_d_off_left_test
#print axioms originalNativeHeadTime_d_split_signed_sum
#print axioms originalNativeHeadTime_d_split_off_moment
end HigherReconstruction.PCDual.GZ.Literal
end
