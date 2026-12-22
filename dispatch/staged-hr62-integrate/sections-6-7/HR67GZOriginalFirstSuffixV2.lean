import HigherReconstruction.HR67GZOriginalWordLengthFloor

/-! Split a complete coefficient series by its literal first letter.
Only the outer sum over the finite alphabet is finite: no suffix
series is replaced by its polynomial truncation. -/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Literal
open CompletedQuotient CompletedGinzburg
open CompletedPathProduct (sumCuts sumCuts_only_first)
open scoped BigOperators Classical
universe u
variable {k I J : Type u} [Field k] {q : GradedQuiver I J}

def originalFirstSuffix (x : q.Path → k) (a : J) : q.Path → k :=
  fun p => if p.start = q.dst a then full q x (q.src a) (a :: p.arrows) else 0

theorem originalFirstSuffix_floor (x : q.Path → k)
    (hx : OriginalLengthFloor 2 x) (a : J) :
    OriginalLengthFloor 1 (originalFirstSuffix x a) := by
  intro p hp
  unfold originalFirstSuffix
  split
  · unfold full
    split
    · exact hx _ (by change (a :: p.arrows).length < 2; simp only [List.length_cons]; omega)
    · rfl
  · rfl

private theorem originalFirstSuffix_full (x : q.Path → k) (a : J)
    (w : List J) (h : q.Composable (q.dst a) w) :
    full q (originalFirstSuffix x a) (q.dst a) w =
      x ⟨q.src a,a :: w,⟨rfl,h⟩⟩ := by
  have hu : q.Composable (q.src a) (a :: w) := ⟨rfl,h⟩
  change (if p : q.Composable (q.dst a) w then
    originalFirstSuffix x a ⟨q.dst a,w,p⟩ else 0) = _
  rw [dif_pos h]
  change (if q.dst a = q.dst a then full q x (q.src a) (a :: w) else 0) = _
  rw [if_pos rfl]
  exact dif_pos hu

theorem originalFirstSuffix_product_nil (x : q.Path → k) (a : J) (v : I) :
    prod (atom (q.src a) [a]) (originalFirstSuffix x a) (⟨v,[],trivial⟩ : q.Path) = 0 := by
  have ha : q.Composable (q.src a) [a] := ⟨rfl,trivial⟩
  unfold prod CompletedPathProduct.mul
  change sumCuts (fun l w => full q (atom (k:=k) (q.src a) [a]) v l *
    full q (originalFirstSuffix x a) (finish q v l) w) [] = 0
  rw [sumCuts,atom_full _ _ ha]
  simp

theorem originalFirstSuffix_product_cons (x : q.Path → k) (a : J) (v : I)
    (b : J) (w : List J) (h : q.Composable v (b :: w)) :
    prod (atom (q.src a) [a]) (originalFirstSuffix x a) (⟨v,b :: w,h⟩ : q.Path) =
      if a = b then x ⟨v,b :: w,h⟩ else 0 := by
  have ha : q.Composable (q.src a) [a] := ⟨rfl,trivial⟩
  unfold prod CompletedPathProduct.mul
  change sumCuts (fun l t => full q (atom (k:=k) (q.src a) [a]) v l *
    full q (originalFirstSuffix x a) (finish q v l) t) (b :: w) = _
  rw [sumCuts,sumCuts_only_first]
  · have hz : full q (atom (k:=k) (q.src a) [a]) v [] = 0 := by
      rw [atom_full _ _ ha]
      simp
    rw [hz,zero_mul,zero_add]
    change full q (atom (k:=k) (q.src a) [a]) v [b] *
      full q (originalFirstSuffix x a) (q.dst b) w = _
    rw [atom_full _ _ ha]
    by_cases hab : a = b
    · subst b
      have hv : q.src a = v := h.1
      subst v
      rw [if_pos (show q.src a = q.src a ∧ [a] = [a] from ⟨rfl,rfl⟩),one_mul,if_pos rfl]
      exact originalFirstSuffix_full x a w h.2
    · simp [hab,Ne.symm hab]
  · intro l t hl
    change full q (atom (k:=k) (q.src a) [a]) v (b :: l) *
      full q (originalFirstSuffix x a) (finish q v (b :: l)) t = 0
    have hn : b :: l ≠ [a] := fun he => hl (List.cons.inj he).2
    rw [atom_full _ _ ha,if_neg (fun hh => hn hh.2),zero_mul]

theorem originalFirstSuffix_factorization [Fintype J] (x : q.Path → k)
    (hx : OriginalLengthFloor 1 x) :
    x = ∑ a : J, prod (atom (q.src a) [a]) (originalFirstSuffix x a) := by
  symm
  funext p
  rcases p with ⟨v,w,h⟩
  rw [Finset.sum_apply]
  cases w with
  | nil =>
    simp only [originalFirstSuffix_product_nil, Finset.sum_const_zero]
    exact (hx ⟨v,[],h⟩ (by change (0 : ℕ) < 1; exact Nat.zero_lt_succ 0)).symm
  | cons b w =>
    simp only [originalFirstSuffix_product_cons]
    rw [Finset.sum_eq_single b]
    · simp
    · intro a _ ha
      exact if_neg ha
    · intro he
      exact (he (Finset.mem_univ b)).elim

#print axioms originalFirstSuffix_floor
#print axioms originalFirstSuffix_product_nil
#print axioms originalFirstSuffix_product_cons
#print axioms originalFirstSuffix_factorization
end HigherReconstruction.PCDual.GZ.Literal
end
