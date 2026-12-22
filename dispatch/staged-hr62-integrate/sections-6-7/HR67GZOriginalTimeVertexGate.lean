import HigherReconstruction.HR67GZOriginalTimeWords

/-! The literal start-vertex projection and the exact coefficient gates
for the original, uncut time commutator. -/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Literal
open CompletedQuotient CompletedGinzburg
open CompletedPathProduct (sumCuts sumCuts_only_first)
open scoped Classical BigOperators
universe u
variable {k I J : Type u} [Field k] {q : GradedQuiver I J}

theorem originalCoefficientVertex_left (i : I) (x : q.Path → k) (p : q.Path) :
    prod (atom (q:=q) i []) x p = if p.start = i then x p else 0 := by
  change sumCuts (fun l r => full q (atom i []) p.start l *
    full q x (finish q p.start l) r) p.arrows = _
  rw [sumCuts_only_first]
  · rw [atom_full _ _ (show q.Composable i [] from trivial)]
    have hu : full q x p.start p.arrows = x p := by
      unfold full
      rw [dif_pos p.valid]
    change (if p.start = i ∧ ([] : List J) = [] then (1 : k) else 0) *
      full q x p.start p.arrows = _
    rw [hu]
    by_cases h : p.start = i
    · simp [h]
    · simp [h]
  · intro l r h
    rw [atom_full _ _ (show q.Composable i [] from trivial), if_neg (fun H => h H.2), zero_mul]

theorem originalTimeTerm_support_value (i : I) (a : J) (p : (gamma q).Path) :
    originalTimeTerm (k:=k) q i a p =
      (if q.src a = i ∧ p.start = i ∧ p.arrows = [original a, reverse a] then (1 : k) else 0) -
      (if q.dst a = i ∧ p.start = i ∧ p.arrows = [reverse a, original a] then (1 : k) else 0) := by
  change
    (if q.src a = i then atom (k:=k) (q:=gamma q) i [original a, reverse a] else 0) p -
      (if q.dst a = i then atom (k:=k) (q:=gamma q) i [reverse a, original a] else 0) p = _
  refine congrArg₂ (· - ·) ?_ ?_
  · by_cases h : q.src a = i
    · rw [if_pos h]
      simp [atom, h]
    · simp [h]
  · by_cases h : q.dst a = i
    · rw [if_pos h]
      simp [atom, h]
    · simp [h]

theorem originalTime_bracket_support_value (s : Finset J) (i : I) (p : (gamma q).Path) :
    bracket q k s i p = ∑ a ∈ s,
      ((if q.src a = i ∧ p.start = i ∧ p.arrows = [original a, reverse a] then (1 : k) else 0) -
       (if q.dst a = i ∧ p.start = i ∧ p.arrows = [reverse a, original a] then (1 : k) else 0)) := by
  rw [originalTime_bracket_as_words, Finset.sum_apply]
  exact Finset.sum_congr rfl (fun a _ => originalTimeTerm_support_value i a p)

theorem originalTime_bracket_off_length_two (s : Finset J) (i : I) (p : (gamma q).Path)
    (h : p.arrows.length ≠ 2) : bracket q k s i p = 0 := by
  rw [originalTime_bracket_support_value]
  apply Finset.sum_eq_zero
  intro a _
  have h₁ : p.arrows ≠ [original a, reverse a] := fun he => h (congrArg List.length he)
  have h₂ : p.arrows ≠ [reverse a, original a] := fun he => h (congrArg List.length he)
  simp [h₁, h₂]

#print axioms originalCoefficientVertex_left
#print axioms originalTime_bracket_support_value
#print axioms originalTime_bracket_off_length_two
end HigherReconstruction.PCDual.GZ.Literal
end
