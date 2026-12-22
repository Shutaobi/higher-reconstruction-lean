import HigherReconstruction.XZBarExtra

/-!
# The normalized free bar, with exact arity

The total domain is stored as a finite-support space; Clean n
specifies the normalized summands at exactly n bars. This prevents
confusing an element of the full unnormalized complex with a basis
element in the normalized quotient.
-/

noncomputable section
namespace HigherReconstruction.AbsoluteFixture.Shuffle.Reverse
open Finsupp XZ
universe u
variable {k : Type u} [Field k]

inductive Clean (n : ℕ) : Outer k → Prop where
  | zero : Clean n 0
  | basis (a : ℤ) (w : List ℤ) (b : ℤ) (hn : 0 ∉ w) (hl : w.length = n) : Clean n (elem a w b)
  | add {x y} : Clean n x → Clean n y → Clean n (x+y)
  | smul (r : k) {x} : Clean n x → Clean n (r • x)

theorem Clean.sub {n : ℕ} {x y : Outer k} (hx : Clean n x) (hy : Clean n y) :
    Clean n (x-y) := by simpa [sub_eq_add_neg] using hx.add (hy.smul (-1))

theorem clean_ol (a : ℤ) {n : ℕ} {v : Outer k} (hv : Clean n v) :
    Clean n (ol a v) := by
  induction hv with
  | zero => rw [map_zero]; exact .zero
  | add _ _ h h' => rw [map_add]; exact .add h h'
  | smul c _ h => rw [map_smul]; exact .smul c h
  | basis p w r hn hl => rw [ol_elem]; exact .smul _ (.basis _ _ _ hn hl)
theorem clean_ort (a : ℤ) {n : ℕ} {v : Outer k} (hv : Clean n v) :
    Clean n (ort a v) := by
  induction hv with
  | zero => rw [map_zero]; exact .zero
  | add _ _ h h' => rw [map_add]; exact .add h h'
  | smul c _ h => rw [map_smul]; exact .smul c h
  | basis p w r hn hl => rw [ort_elem]; exact .smul _ (.smul _ (.basis _ _ _ hn hl))
theorem clean_H {n : ℕ} {v : Outer k} (hv : Clean n v) : Clean (n+1) (H v) := by
  induction hv with
  | zero => rw [map_zero]; exact .zero
  | add _ _ h h' => rw [map_add]; exact .add h h'
  | smul c _ h => rw [map_smul]; exact .smul c h
  | basis p w r hn hl =>
    rw [H_elem];split
    · exact .zero
    · rename_i hp
      exact .smul _ (.basis _ _ _ (by simp [hn,Ne.symm hp]) (by simp [hl]))

theorem clean_inside (w : List ℤ) (hn : 0 ∉ w) :
    Clean (w.length-1) (inner (inside (k := k) w)) := by
  induction w with
  | nil => rw [inside,map_zero]; exact .zero
  | cons a w ih =>
    cases w with
    | nil => rw [inside,map_zero]; exact .zero
    | cons b w =>
      simp only [List.mem_cons,not_or] at hn
      rw [inside,map_smul,map_add]
      apply Clean.smul;apply Clean.add
      · unfold merge;split
        · rw [map_zero]; exact .zero
        · rename_i hg
          rw [map_smul,inner_cell]
          exact .smul _ (.basis _ _ _ (by simp [hn.2.2,Ne.symm hg]) (by simp))
      · rw [← H_pref a (Ne.symm hn.1)]
        simpa using clean_H (clean_ol a (ih (by simp [hn.2.1,hn.2.2])))

theorem clean_last (w : List ℤ) (hn : 0 ∉ w) :
    Clean (w.length-1) (last (k := k) w) := by
  induction w using List.reverseRecOn with
  | nil => exact .zero
  | append_singleton v a =>
    rw [last_apply,right_cell]
    exact .smul _ (.basis _ _ _ (fun h => hn (List.mem_append_left _ h)) (by simp))

theorem clean_first (w : List ℤ) (hn : 0 ∉ w) :
    Clean (w.length-1) (first (k := k) w) := by
  cases w with
  | nil => exact .zero
  | cons a w =>
    rw [first,left_cell]
    exact .basis _ _ _ (fun h => hn (List.mem_cons_of_mem _ h)) (by simp)

theorem clean_dBar (w : List ℤ) (hn : 0 ∉ w) :
    Clean (w.length-1) (dBar (atom (k := k) w)) := by
  rw [dBar_apply,F_atom,R_atom,I_atom]
  exact ((clean_first w hn).sub (clean_last w hn)).add (clean_inside w hn)

theorem clean_diff {n : ℕ} {v : Outer k} (hv : Clean n v) : Clean (n-1) (barDiff v) := by
  induction hv with
  | zero => rw [map_zero]; exact .zero
  | add _ _ h h' => rw [map_add]; exact .add h h'
  | smul c _ h => rw [map_smul]; exact .smul c h
  | basis p w r hn hl =>
    rw [barDiff_elem,← hl]
    exact .smul _ (clean_ol _ (clean_ort _ (clean_dBar w hn)))

#print axioms clean_H
#print axioms clean_dBar
#print axioms clean_diff
end HigherReconstruction.AbsoluteFixture.Shuffle.Reverse
