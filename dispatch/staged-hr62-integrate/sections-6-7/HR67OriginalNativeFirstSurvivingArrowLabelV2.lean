import HigherReconstruction.HR67OriginalNativeShortMissEndpoints
import HigherReconstruction.GZCore

/-! A nonempty surviving short path in degree zero is literally
one of the original doubled-quiver arrow labels, with both old
endpoints the surviving vertex. Reverse letters and time loops
are excluded by their actual degrees. -/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Literal
open CompletedQuotient CompletedGinzburg
open CompletedPathProduct (wordDegree)
open scoped Classical
variable {J : Type} (q : GradedQuiver (Option Unit) J)

local notation "Γq" => (gamma q)
local notation "L" => (pathLength (q:=Γq))

private theorem short_nonempty_singleton {α : Type} (s : List α)
    (hlen : s.length ≤ 1) (hne : s ≠ []) : ∃ a : α, s = [a] := by
  cases s with
  | nil => exact (hne rfl).elim
  | cons a t =>
    have ht : t.length = 0 := by
      simp only [List.length_cons] at hlen
      omega
    exact ⟨a, congrArg (List.cons a) (List.length_eq_zero_iff.mp ht)⟩

private theorem originalLetter_of_zero_degree (Q : GradedQuiver (Option Unit) J)
    (l : Letter (Option Unit) J) (h : (gamma Q).deg l = 0) : ∃ a : J, l = original a := by
  rcases l with l | i
  · rcases l with a | a
    · exact ⟨a,rfl⟩
    · change (1 : ℕ) = 0 at h
      omega
  · change (2 : ℕ) = 0 at h
    omega

theorem originalNativeFirstSurvivingNonempty_originalArrow
    (p : JetQuotient.Short L 1) (havoid : ¬ (gamma q).Visits none p.val.val)
    (hne : p.val.val.arrows ≠ []) :
    ∃ a : J, p.val.val.arrows = [original a] ∧ q.src a = some () ∧ q.dst a = some () := by
  obtain ⟨l,hl⟩ := short_nonempty_singleton p.val.val.arrows p.property hne
  have hd : degree (Option Unit) (Letter (Option Unit) J) Γq p.val.val = 0 := p.val.property
  have hdeg : (gamma q).deg l = 0 := by
    unfold degree wordDegree at hd
    rw [hl] at hd
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hd
    omega
  obtain ⟨a, ha⟩ := originalLetter_of_zero_degree q l hdeg
  have hw : p.val.val.arrows = [original a] := hl.trans (congrArg (fun l => [l]) ha)
  obtain ⟨hstart,hend⟩ := (originalNativeFirstShort_missNone_iff Γq p).mp havoid
  have ht : (gamma q).Composable p.val.val.start [original a] := by
    rw [← hw]
    exact p.val.val.valid
  have hsrc : q.src a = p.val.val.start ∧ True := ht
  have hdst : q.dst a = some () := by
    rw [hw] at hend
    exact hend
  exact ⟨a, hw, hsrc.1.trans hstart, hdst⟩

#print axioms originalNativeFirstSurvivingNonempty_originalArrow
end HigherReconstruction.PCDual.GZ.Literal
