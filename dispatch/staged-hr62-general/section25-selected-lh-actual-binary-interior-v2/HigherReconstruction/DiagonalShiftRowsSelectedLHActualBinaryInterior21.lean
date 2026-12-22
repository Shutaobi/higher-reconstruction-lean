import HigherReconstruction.DiagonalShiftRowsSelectedLHActualBinaryEndpoint21

/-! The full signed insertion through a distinguished *interior* literal
unit.  The two touching insertions cancel; the other terms are precisely
the original insertions on the left and on the right. This concerns one
indicated occurrence and uses no transferred square or uniqueness of it. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.ShiftRows.Native
open ContactDescent.Small ContactDescent.Small.SelectedCells
open ContactDescent.Small.SelectedCells.FiniteTw
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
open DiagonalTower DiagonalClasses DiagonalEnriched
open scoped Classical TensorProduct

variable {k : Type} [Field k] {D : Category.{0,0,1} k} {E T : D.Obj}
    (S : ShiftRows D E T)

local notation "δ" => selectedLHBinaryPerturbation21 S

private theorem selectedLHActualBinaryInteriorFormula21 (u : Slot.{0})
    (l r : List (Letter S)) (a b : Letter S)
    (ha : (inc S).target a = u) (hb : (inc S).source b = u) :
    δ (word (((l++[a])++[one S u])++(b::r))) =
      δ (word (l++[a])) * word [one S u] * word (b::r) +
        parity (g S) (word ((l++[a])++[one S u])) * δ (word (b::r)) := by
  induction l with
  | nil =>
      change δ (word (a::one S u::b::r)) =
        δ (word [a]) * word [one S u] * word (b::r) +
          parity (g S) (word [a,one S u]) * δ (word (b::r))
      have dr : selectedLHBinaryPerturbationRows21 S [a,one S u] =
          -(koszulSign k (g S a) • Finsupp.single a 1) := by
        rw [← ha]
        exact selectedLHActualBinaryUnitRight21 S a
      have dl : δ (word (one S u::b::r)) =
          word (b::r) - word [one S u] * δ (word (b::r)) := by
        rw [← hb]
        exact selectedLHActualBinaryWordLeftUnit21 S b r
      have deg : degree (g S) [a,one S u] = g S a + g S (one S u) := by
        simp [degree]
      have se : koszulSign k (g S (one S u)) = -1 := by
        change koszulSign k ((0 : ℤ)-1) = -1
        unfold koszulSign
        rw [if_neg (by decide)]
      rw [selectedLHActualBinaryWordCons21 S a (one S u) (b::r), dr, dl,
        selectedLHBinaryPerturbation_single21 S a, zero_mul, zero_mul, zero_add,
        map_neg, map_smul, letter_single, one_smul,
        parity_word, deg, BarMarked.koszulSign_add, se, mul_neg_one, neg_smul]
      simp only [neg_mul, smul_mul_assoc, sub_eq_add_neg]
      have wa : (word [a,one S u] : Words k (Letter S)) =
          word [a] * word [one S u] := word_append [a] [one S u]
      rw [wa, mul_add, mul_neg, smul_add, smul_neg,
        mul_assoc (word (k := k) [a]) (word [one S u]) (δ (word (b::r)))]
      abel
  | cons c l ih =>
      simp only [List.cons_append]
      generalize hz : l++[a] = v at ih ⊢
      cases v with
      | nil => simp at hz
      | cons d v =>
          simp only [List.cons_append] at ih ⊢
          have we : word (k:=k) ((v++[one S u])++(b::r)) =
              word v * word [one S u] * word (b::r) := by
            rw [word_append, word_append]
          have wc : word (k:=k) (c::d::(v++[one S u])) =
              word [c] * word (d::(v++[one S u])) := word_append [c] _
          have degc : degree (g S) (c::d::(v++[one S u])) =
              g S c + degree (g S) (d::(v++[one S u])) := rfl
          have ep : parity (g S) (word (c::d::(v++[one S u])) : Words k (Letter S)) =
              koszulSign k (g S c) •
                (word [c] * parity (g S) (word (d::(v++[one S u])))) := by
            rw [parity_word, parity_word, degc, BarMarked.koszulSign_add,
              wc, mul_smul_comm, smul_smul]
          rw [selectedLHActualBinaryWordCons21 S c d ((v++[one S u])++(b::r)),
            selectedLHActualBinaryWordCons21 S c d v, ih, we, ep]
          simp only [mul_add, smul_add, add_mul, smul_mul_assoc, mul_assoc]
          exact (add_assoc _ _ _).symm

theorem selectedLHActualBinaryWordInteriorUnit21 {i u j : Slot.{0}}
    {l r : List (Letter S)} (p : (inc S).Path i u l) (q : (inc S).Path u j r)
    (hl : l ≠ []) (hr : r ≠ []) :
    δ (word ((l++[one S u])++r)) =
      δ (word l) * word [one S u] * word r +
        parity (g S) (word (l++[one S u])) * δ (word r) := by
  cases l using List.reverseRecOn with
  | nil => exact (hl rfl).elim
  | append_singleton l a =>
      cases r with
      | nil => exact (hr rfl).elim
      | cons b r =>
          obtain ⟨_,_,t⟩ := Composable.cut p
          have ha : (inc S).target a = u := by
            cases t with
            | cons _ h t =>
                cases t
                exact h
          have hb : (inc S).source b = u := by
            cases q with
            | cons h _ _ => exact h
          exact selectedLHActualBinaryInteriorFormula21 S u l r a b ha hb

#print axioms selectedLHActualBinaryWordInteriorUnit21
end HigherReconstruction.PointRecovery.Morita.ShiftRows.Native
end
