import HigherReconstruction.XZBarOrdinary

/-!
# Explicit period cocycles in the ordinary algebraic bar

The first letter is differentiated in the Laurent coordinate:
u^m ↦ m u^(m−1)e and u^m e ↦ 0. Remaining letters use the ordinary
odd-coordinate functional. The proof checks every integer m, including
negative exponents and products normalizing to the scalar unit.
-/
noncomputable section
namespace HigherReconstruction.AbsoluteFixture.Shuffle
open Finsupp XZ PowerSeries
universe u
variable {k : Type u} [Field k]

def half (k : Type u) [Field k] (a : ℤ) : k := ((a / 2 : ℤ) : k)
def lag (c : ℕ → k) (n : ℕ) : k := c (n-1)
omit [Field k] in
@[simp] theorem shift_lag (c : ℕ → k) : shift (lag c) = c := by funext n; simp [shift,lag]

def ev (c : ℕ → k) : List ℤ → k
  | [] => 0
  | a::w => if a%2=0 then half k a * av c w else 0

def extraC (c : ℕ → k) : Functional k := linearCombination k (ev c)
@[simp] theorem extra_atom (c : ℕ → k) (w : List ℤ) : extraC c (atom w) = ev c w := by
  simp [extraC,atom]

theorem extra_pref (c : ℕ → k) (a : ℤ) (x : BW k) :
    extraC c (pref a x) = if a%2=0 then half k a * ordC c x else 0 := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add _ _ h h' => simp only [map_add,h,h']; split <;> simp [mul_add]
  | single w b =>
    rw [show single w b = b • atom w by simp [atom,smul_single]]
    by_cases ha : a%2=0 <;> simp [ev,ha,mul_left_comm]

theorem half_sum {a b : ℤ} (ha : a%2=0) (hb : b%2=0) :
    half k (a+b) = half k a + half k b := by
  unfold half; rw [show (a+b)/2 = a/2 + b/2 by omega,Int.cast_add]

theorem extra_merge (c : ℕ → k) (a b : ℤ) (w : List ℤ) :
    extraC c (merge a b w) =
      if a%2=0 ∧ b%2=0 then (half k a + half k b)*av c w else 0 := by
  by_cases hs : a+b=0
  · by_cases he : a%2=0 ∧ b%2=0
    · rw [if_pos he,← half_sum he.1 he.2,merge,if_pos hs,hs]
      simp [half]
    · simp [merge,hs,he]
  by_cases ha : a%2=0 <;> by_cases hb : b%2=0
  · simp [merge,gradedMul,ev,hs,ha,hb,sum_parity,half_sum ha hb]
  all_goals simp [merge,gradedMul,ev,hs,ha,hb,sum_parity]

theorem extra_inside (c : ℕ → k) (a b : ℤ) (w : List ℤ) :
    extraC c (inside (a::b::w)) =
      if a%2=0 then -ev c (b::w) +
        half k a * (av (lag c) (b::w) - av c (b::w).dropLast) else 0 := by
  rw [inside,map_smul,map_add,extra_merge,extra_pref,ord_inside,sign_prev,av_head,shift_lag]
  by_cases ha : a%2=0 <;> by_cases hb : b%2=0 <;> simp [ev,ha,hb] <;> ring

theorem extra_first (c : ℕ → k) (a b : ℤ) (w : List ℤ) :
    applyOuter 0 (extraC c) (first (a::b::w)) = if a%2=0 then ev c (b::w) else 0 := by
  rw [first_formula,extra_atom,deg_head]
  by_cases ha : a%2=0
  · simp [gradedMul,ha]
  by_cases hb : b%2=0
  · rcases even_or_vanish c w with he|hv
    · have ho : ¬ (b-1+deg w)%2=0 := by omega
      simp [gradedMul,ho,ha]
    · simp [gradedMul,ev,hv]
  · simp [gradedMul,ev,hb]

theorem extra_last_snoc (c : ℕ → k) (a d : ℤ) (w : List ℤ) :
    applyOuter 0 (extraC c) (last ((a::w)++[d])) =
      if a%2=0 then half k a * (av (lag c) (w++[d]) - av c w) else 0 := by
  rw [last_formula,extra_atom,ev,deg_head,av_tail,shift_lag]
  by_cases ha : a%2=0
  · rcases even_or_vanish c w with he|hv
    · have ho : ¬(a-1+deg w)%2=0 := by omega
      by_cases hd : d%2=0
      · have hs : ¬ ((d-1)*(a-1+deg w))%2=0 := by
          have id : (d-1)%2=1 := by omega
          have ia : (a-1+deg w)%2=1 := by omega
          rw [Int.mul_emod,id,ia]; decide
        simp [gradedMul,ha,hd,sgn,hs]
      · simp [gradedMul,ho,ha,hd]
    · simp [gradedMul,hv,ha]
  · simp [gradedMul,ha]

theorem extra_last (c : ℕ → k) (a : ℤ) (w : List ℤ) (hw : w ≠ []) :
    applyOuter 0 (extraC c) (last (a::w)) =
      if a%2=0 then half k a * (av (lag c) w - av c w.dropLast) else 0 := by
  simpa only [List.cons_append,List.dropLast_concat_getLast] using
    extra_last_snoc c a (w.getLast hw) w.dropLast

theorem extra_cycle (c : ℕ → k) : IsCycle (extraC c) := by
  intro w
  rw [cocycle_formula]
  match w with
  | [] => simp [first,last,inside]
  | [a] =>
    rw [first_formula,show [a]=[]++[a] from rfl,last_formula]
    simp [inside,ev,gradedMul]
  | a::b::w =>
    rw [extra_first,extra_last _ _ _ (List.cons_ne_nil _ _),extra_inside]
    split <;> abel

theorem ev_run (c : ℕ → k) (n : ℕ) : ev c (run n) = 0 := by
  cases n with
  | zero => rfl
  | succ i => simp [run_front,ev]

theorem ev_ins (c : ℕ → k) (i j : ℕ) : ev c (ins i j) = if i=0 then c j else 0 := by
  cases i with
  | zero =>
    change ev c (2::run j) = _
    have hh : half k 2 = 1 := by unfold half; rw [show (2:ℤ)/2=1 by decide,Int.cast_one]
    simp [ev,av_run,hh]
  | succ i => simp [ins_front,ev]

theorem extra_h (c : ℕ → k) (n : ℕ) : extraC c (h n) = c n := by
  simp only [h,map_sum,extra_atom,ev_ins]
  cases n with
  | zero => simp
  | succ n => rw [Finset.Nat.sum_antidiagonal_succ]; simp

theorem extra_read (c : ℕ → k) : readBar (extraC c) = (0,PowerSeries.mk c) := by
  apply Prod.ext <;> apply PowerSeries.ext <;> intro n
  · simp [readBar,p,ev_run]
  · simp [readBar,extra_h]

#print axioms extra_cycle
#print axioms extra_read
end HigherReconstruction.AbsoluteFixture.Shuffle
