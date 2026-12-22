import HigherReconstruction.HR67GZOriginalNativeHeadTimeSplitTests
import HigherReconstruction.HR67GZOriginalNativeHeadTimeRewriteRead
import HigherReconstruction.HR67GZOriginalNativeHeadTimeReversedRewriteRead

/-! Exact support of the one-h coefficient for the same h·t_none.
A source label has sign -1 and a target label +1. Even for a loop
the actual tagged first letters distinguish these labels. -/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Literal
open CompletedFiltration CompletedQuotient CompletedGinzburg PCTensor
open scoped Classical

section Labels
variable {J : Type} (q : GradedQuiver (Option Unit) J)

/-- The two original oriented moment selectors, without merging the tags
when an arrow begins and ends at the marked vertex. -/
def originalHeadTimeMomentLabel (p : (gamma q).Path) : J ⊕ J → Prop
  | .inl a => q.src a = none ∧ p.arrows = [original a, reverse a]
  | .inr a => q.dst a = none ∧ p.arrows = [reverse a, original a]

private theorem originalHeadTimeMomentLabel_head (p : (gamma q).Path)
    (t : J ⊕ J) (ht : originalHeadTimeMomentLabel q p t) :
    ∃ tail : List (Letter (Option Unit) J), p.arrows = Sum.inl t :: tail := by
  cases t with
  | inl a =>
    change q.src a = none ∧ p.arrows = [original a, reverse a] at ht
    exact ⟨[reverse a], ht.2⟩
  | inr a =>
    change q.dst a = none ∧ p.arrows = [reverse a, original a] at ht
    exact ⟨[original a], ht.2⟩

theorem originalHeadTimeMomentLabel_unique (p : (gamma q).Path) (t u : J ⊕ J)
    (ht : originalHeadTimeMomentLabel q p t)
    (hu : originalHeadTimeMomentLabel q p u) : t = u := by
  obtain ⟨v, hv⟩ := originalHeadTimeMomentLabel_head q p t ht
  obtain ⟨w, hw⟩ := originalHeadTimeMomentLabel_head q p u hu
  have h : (Sum.inl t : Letter (Option Unit) J) = Sum.inl u :=
    (List.cons.inj (hv.symm.trans hw)).1
  exact Sum.inl.inj h

private theorem originalHeadTimePath_ext {p p' : (gamma q).Path}
    (hs : p.start = p'.start) (ha : p.arrows = p'.arrows) : p = p' := by
  rcases p with ⟨v,w,hv⟩
  rcases p' with ⟨v',w',hv'⟩
  change v = v' at hs
  change w = w' at ha
  subst v'
  subst w'
  rfl

end Labels

variable {k J : Type} [Field k] [Fintype J] {q : GradedQuiver (Option Unit) J}

-- The skeleton witnesses in the checked rewrite entries use this selector.
local instance : DecidableEq (Option Unit) := fun i j => Classical.propDecidable (i = j)

theorem originalNativeHeadTime_d_split_label_read
    (E : CoefficientDifferential (k:=k) (gamma q))
    (hMoment : ((E.differential.pc (none : Option Unit)).space.data.pc.d)
      (originalTotalPCTime E) = originalTotalPCMoment E)
    (l p : (gamma q).Path) (hp : p.start = none)
    (hl : l.start = none ∧ l.arrows = []) (t : J ⊕ J)
    (ht : originalHeadTimeMomentLabel q p t) :
    let D := (E.differential.algebra (none : Option Unit)).pointed
    let x := (E.differential.pathChart (none : Option Unit)).single none [time none]
    D.bar.d (D.actualHeadHWord x) 1 (originalNativeOneHSplitTest E none l p) =
      Sum.elim (fun _ : J => (-1 : k)) (fun _ : J => (1 : k)) t := by
  let D := (E.differential.algebra (none : Option Unit)).pointed
  let x := (E.differential.pathChart (none : Option Unit)).single none [time none]
  change D.bar.d (D.actualHeadHWord x) 1 (originalNativeOneHSplitTest E none l p) = _
  have hPath : l = (⟨none, [], trivial⟩ : (gamma q).Path) :=
    originalHeadTimePath_ext q hl.1 hl.2
  have hTest : originalNativeOneHSplitTest E none l p = originalNativeHeadHTest E none p :=
    (congrArg (fun w => originalNativeOneHSplitTest E none w p) hPath).trans
      (originalNativeOneHSplitTest_empty E none p)
  rw [hTest]
  cases t with
  | inl a =>
    change D.bar.d (D.actualHeadHWord x) 1 (originalNativeHeadHTest E none p) = (-1 : k)
    change q.src a = none ∧ p.arrows = [original a, reverse a] at ht
    have he : p = originalHeadMomentPath q none a ht.1 :=
      originalHeadTimePath_ext q hp ht.2
    rw [he]
    exact (originalNativeHeadTime_d_rewrite_entry E hMoment a ht.1).trans
      (originalHeadTimeRewriteTerm_eval (k:=k) q none a ht.1)
  | inr a =>
    change D.bar.d (D.actualHeadHWord x) 1 (originalNativeHeadHTest E none p) = (1 : k)
    change q.dst a = none ∧ p.arrows = [reverse a, original a] at ht
    have he : p = originalHeadReversedMomentPath q none a ht.1 :=
      originalHeadTimePath_ext q hp ht.2
    rw [he]
    exact (originalNativeHeadTime_d_reversed_rewrite_entry E hMoment a ht.1).trans
      (originalHeadTimeReversedRewriteTerm_eval (k:=k) q none a ht.1)

/-- The literal projected coefficient is nonzero exactly for the initial
empty left test and one unique original oriented moment term. -/
theorem originalNativeHeadTime_d_split_ne_zero_iff
    (E : CoefficientDifferential (k:=k) (gamma q))
    (hMoment : ((E.differential.pc (none : Option Unit)).space.data.pc.d)
      (originalTotalPCTime E) = originalTotalPCMoment E)
    (l p : (gamma q).Path) (hp : p.start = none) :
    let D := (E.differential.algebra (none : Option Unit)).pointed
    let x := (E.differential.pathChart (none : Option Unit)).single none [time none]
    D.bar.d (D.actualHeadHWord x) 1 (originalNativeOneHSplitTest E none l p) ≠ 0 ↔
      (l.start = none ∧ l.arrows = []) ∧ ∃! t : J ⊕ J, originalHeadTimeMomentLabel q p t := by
  let D := (E.differential.algebra (none : Option Unit)).pointed
  let x := (E.differential.pathChart (none : Option Unit)).single none [time none]
  change D.bar.d (D.actualHeadHWord x) 1 (originalNativeOneHSplitTest E none l p) ≠ 0 ↔ _
  constructor
  · intro hNonzero
    have hLeft : l.start = none ∧ l.arrows = [] := by
      by_contra hOff
      exact hNonzero (originalNativeHeadH_d_off_left_test E none x l p hOff)
    refine ⟨hLeft, ?_⟩
    by_cases hLabels : ∃ t, originalHeadTimeMomentLabel q p t
    · obtain ⟨t,ht⟩ := hLabels
      exact ⟨t, ht, fun u hu => originalHeadTimeMomentLabel_unique q p u t hu ht⟩
    · exfalso
      apply hNonzero
      exact originalNativeHeadTime_d_split_off_moment E hMoment l p hp
        (fun a => ⟨fun ha => hLabels ⟨Sum.inr a, ha⟩,
          fun ha => hLabels ⟨Sum.inl a, ha⟩⟩)
  · rintro ⟨hl,t,ht,_⟩
    have he : D.bar.d (D.actualHeadHWord x) 1 (originalNativeOneHSplitTest E none l p) =
        Sum.elim (fun _ : J => (-1 : k)) (fun _ : J => (1 : k)) t :=
      originalNativeHeadTime_d_split_label_read E hMoment l p hp hl t ht
    have hs : Sum.elim (fun _ : J => (-1 : k)) (fun _ : J => (1 : k)) t ≠ (0 : k) := by
      cases t with
      | inl _ => exact neg_ne_zero.mpr one_ne_zero
      | inr _ => exact one_ne_zero
    exact fun hz => hs (he.symm.trans hz)

#print axioms originalHeadTimeMomentLabel_unique
#print axioms originalNativeHeadTime_d_split_label_read
#print axioms originalNativeHeadTime_d_split_ne_zero_iff
end HigherReconstruction.PCDual.GZ.Literal
end
