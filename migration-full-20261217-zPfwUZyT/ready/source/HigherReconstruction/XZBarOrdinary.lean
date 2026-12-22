import HigherReconstruction.XZBarBoundary

/-!
# Explicit ordinary bar cocycles for arbitrary sequences

For an unrestricted sequence c, a word of length n has coefficient c_n
if all its entries are odd, and zero otherwise. This applies to negative
as well as positive Laurent exponents. The cancellation proof runs on
arbitrary finite lists, not only on the comparison generators.
-/
noncomputable section
namespace HigherReconstruction.AbsoluteFixture.Shuffle
open Finsupp XZ PowerSeries
universe u
variable {k : Type u} [Field k]

def shift (c : ℕ → k) (n : ℕ) := c (n+1)
def av (c : ℕ → k) (w : List ℤ) : k :=
  if ∀ a ∈ w, a%2 ≠ 0 then c w.length else 0
def ordC (c : ℕ → k) : Functional k := linearCombination k (av c)

@[simp] theorem ord_atom (c : ℕ → k) (w : List ℤ) : ordC c (atom w) = av c w := by
  simp [ordC,atom]

@[simp] theorem av_nil (c : ℕ → k) : av c [] = c 0 := by simp [av]
theorem av_head (c : ℕ → k) (a : ℤ) (w : List ℤ) :
    av c (a::w) = if a%2=0 then 0 else av (shift c) w := by
  by_cases h : a%2=0 <;> simp [av,shift,h]
theorem av_tail (c : ℕ → k) (a : ℤ) (w : List ℤ) :
    av c (w++[a]) = if a%2=0 then 0 else av (shift c) w := by
  have hh : (∀ b ∈ w++[a], b%2 ≠ 0) ↔ (∀ b ∈ w,b%2 ≠ 0) ∧ a%2 ≠ 0 := by
    simp only [List.mem_append,List.mem_singleton]
    constructor
    · intro h; exact ⟨fun b hb => h b (.inl hb),h a (.inr rfl)⟩
    · rintro ⟨h,ha⟩ b (hb|rfl)
      · exact h b hb
      · exact ha
  by_cases h : a%2=0 <;> simp only [av,hh,List.length_append,List.length_singleton,
    h,ne_eq,not_true_eq_false,not_false_eq_true,and_true,and_false,if_true,if_false,shift]

theorem deg_head (a : ℤ) (w : List ℤ) : deg (a::w) = a-1 + deg w := by simp [deg]

theorem even_or_vanish (c : ℕ → k) (w : List ℤ) : deg w % 2 = 0 ∨ av c w = 0 := by
  induction w generalizing c with
  | nil => left; rfl
  | cons a w ih =>
    rw [av_head,deg_head]
    by_cases ha : a%2=0
    · right; simp [ha]
    · rcases ih (shift c) with he|hv
      · left; omega
      · right; simp [ha,hv]

theorem ord_pref (c : ℕ → k) (a : ℤ) (x : BW k) :
    ordC c (pref a x) = if a%2=0 then 0 else ordC (shift c) x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add _ _ h h' => simp only [map_add,h,h']; split <;> simp
  | single w b =>
    rw [show single w b = b • atom w by simp [atom,smul_single]]
    by_cases h : a%2=0 <;> simp [av_head,h]

theorem ord_merge (c : ℕ → k) (a b : ℤ) (w : List ℤ) :
    ordC c (merge a b w) =
      if (a+b)%2=0 then 0 else av (shift c) w := by
  by_cases h : (a+b)%2=0
  · by_cases hs : a+b=0 <;> simp [merge,av_head,h,hs]
  · have hn : a+b ≠ 0 := by omega
    have h' : a%2=0 ∨ b%2=0 := by omega
    simp [merge,av_head,gradedMul,hn,h,h']

theorem sign_prev (a : ℤ) : sgn k (a-1) = if a%2=0 then -1 else 1 := by
  by_cases ha : a%2=0 <;> simp [sgn,prev,ha]

theorem ord_inside (c : ℕ → k) (a : ℤ) (w : List ℤ) :
    ordC c (inside (a::w)) = av c (a::w).dropLast - av c w := by
  induction w generalizing a c with
  | nil => simp [inside]
  | cons b w ih =>
    rw [inside,map_smul,map_add,ord_merge,ord_pref,ih (shift c) b, List.dropLast_cons₂,
      av_head,av_head,sign_prev]
    by_cases ha : a%2=0 <;> by_cases hb : b%2=0 <;> simp [ha,hb,sum_parity]

theorem ord_first (c : ℕ → k) (a : ℤ) (w : List ℤ) :
    applyOuter 0 (ordC c) (first (a::w)) = av c w := by
  rw [first_formula,ord_atom]
  rcases even_or_vanish c w with he|hv
  · simp [gradedMul,he]
  · simp [gradedMul,hv]

theorem ord_last_snoc (c : ℕ → k) (w : List ℤ) (a : ℤ) :
    applyOuter 0 (ordC c) (last (w++[a])) = av c w := by
  rw [last_formula,ord_atom]
  rcases even_or_vanish c w with he|hv
  · have hs : ((a-1)*deg w)%2=0 := by rw [Int.mul_emod,he,mul_zero]; rfl
    simp [gradedMul,he,sgn,hs]
  · simp [gradedMul,hv]

theorem ord_last (c : ℕ → k) (w : List ℤ) (hw : w ≠ []) :
    applyOuter 0 (ordC c) (last w) = av c w.dropLast := by
  simpa only [List.dropLast_concat_getLast] using ord_last_snoc c w.dropLast (w.getLast hw)

theorem ordinary_cycle (c : ℕ → k) : IsCycle (ordC c) := by
  intro w
  rw [cocycle_formula]
  cases w with
  | nil => simp [first,last,inside]
  | cons a w =>
    rw [ord_first,ord_last _ _ (List.cons_ne_nil _ _),ord_inside]; abel

theorem av_run (c : ℕ → k) (n : ℕ) : av c (run n) = c n := by simp [av,run]
theorem av_ins (c : ℕ → k) (i j : ℕ) : av c (ins i j) = 0 := by
  have he : 2 ∈ ins i j := by simp [ins]
  have hn : ¬∀ a ∈ ins i j,a%2≠0 := fun h => h 2 he rfl
  simp [av,hn]

theorem ordinary_read (c : ℕ → k) : readBar (ordC c) = (PowerSeries.mk c,0) := by
  apply Prod.ext <;> apply PowerSeries.ext <;> intro n <;>
    simp [readBar,p,h,av_run,av_ins,map_sum]

#print axioms ordinary_cycle
#print axioms ordinary_read
end HigherReconstruction.AbsoluteFixture.Shuffle
