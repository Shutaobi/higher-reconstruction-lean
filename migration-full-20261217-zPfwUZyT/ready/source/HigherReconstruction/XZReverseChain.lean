import HigherReconstruction.XZReverseWords

/-!
# Reverse comparison on every normalized free bar cell

The end signs, mergers and right action are computed independently.
All equalities here hold before applying any cochains.  The reverse
map kills degenerate cells; the formulas also cover arbitrary words.
-/

noncomputable section
namespace HigherReconstruction.AbsoluteFixture.Shuffle.Reverse
open Finsupp XZ
universe u
variable {k : Type u} [Field k]

theorem q_cases (w : List ℤ) : q (k := k) w = 0 ∨ q (k := k) w = 1 := by
  unfold q av; split <;> simp

theorem rev_first (a b : ℤ) (w : List ℤ) :
    outerRev (first (k := k) (a::b::w)) =
    (q w : k) • actL a (b-1) (M (k := k) b w.length) := by
  rw [first,rev_left,back,map_smul]
  rcases parity_q (k := k) w with he | hv
  · have hh : deg (b::w)%2=0 ↔ (b-1)%2=0 := by rw [deg_head];omega
    simp [actL,shiftE,shiftA,hh]
  · simp [hv]

theorem rev_last_snoc (a c : ℤ) (w : List ℤ) :
    outerRev (last (k := k) (a::(w++[c]))) =
      (q w : k) • sgn k (a-1) • M (k := k) a w.length -
      (q (w++[c]) : k) • (sgn k (a-1) • M (k := k) a w.length -
        shiftE (a-1) (M (k := k) a w.length)) := by
  rw [← List.cons_append,last_apply,map_smul,rev_right,back,map_smul,q_tail]
  rcases q_cases (k := k) w with hz|ho
  · simp [hz]
  · have he : deg w % 2 = 0 := (parity_q (k := k) w).resolve_right (by rw [ho]; exact one_ne_zero)
    have hh : deg (a::w)%2=0 ↔ (a-1)%2=0 := by rw [deg_head];omega
    by_cases hc : c%2=0
    · have hc' : (c-1)%2=1 := by omega
      have hs : sgn k ((c-1)*deg (a::w)) = sgn k (a-1) := by
        simp [sgn,Int.mul_emod,hc',hh]
      simp [ho,actR,hc,hs]
    · have hc' : (c-1)%2=0 := by omega
      have hs : sgn k ((c-1)*deg (a::w)) = 1 := by simp [sgn,Int.mul_emod,hc']
      simp [ho,actR,hc,hs,shiftE,hh]

theorem rev_last (a b : ℤ) (w : List ℤ) :
    outerRev (last (k := k) (a::b::w)) =
      (q (b::w).dropLast : k) • sgn k (a-1) • M (k := k) a w.length -
      (q (b::w) : k) • (sgn k (a-1) • M (k := k) a w.length -
        shiftE (a-1) (M (k := k) a w.length)) := by
  simpa only [List.dropLast_concat_getLast,List.length_dropLast,List.length_cons,
    Nat.add_sub_cancel] using rev_last_snoc (k := k) a
      ((b::w).getLast (List.cons_ne_nil _ _)) ((b::w).dropLast)

theorem rev_inside (a b : ℤ) (w : List ℤ) :
    rev (inside (k := k) (a::b::w)) =
      (q w : k) • sgn k (a-1) •
        (gradedMul a b (1 : k) 1 • M (k := k) (a+b) w.length - M a w.length) +
      (q (b::w).dropLast : k) • sgn k (a-1) • M (k := k) a w.length := by
  rw [inside,map_smul,map_add,rev_merge,rev_pref_inside]
  rw [sub_smul (q (k := k) (b::w).dropLast) (q w) (M (k := k) a w.length),
    smul_add,smul_sub,smul_comm (sgn k (a-1)) (q (k := k) w),
    smul_comm (sgn k (a-1)) (q (k := k) w),
    smul_comm (sgn k (a-1)) (q (k := k) (b::w).dropLast),smul_sub,smul_sub]
  abel

theorem rev_diff (a : ℤ) (w : List ℤ) :
    d (deg (a::w)) (back (k := k) (a::w)) =
      (q w : k) • d (a-1) (M (k := k) a w.length) := by
  rw [back,map_smul]
  rcases parity_q (k := k) w with he|hv
  · have hh : deg (a::w)%2=0 ↔ (a-1)%2=0 := by rw [deg_head];omega
    simp [d,hh]
  · simp [hv]

theorem rev_chain (w : List ℤ) :
    d (deg w) (rev (atom (k := k) w)) = outerRev (dBar (atom w)) := by
  rw [rev_atom,dBar_apply,F_atom,R_atom,I_atom,map_add,map_sub,rev_inner]
  cases w with
  | nil => simpa [first,last,inside,deg,back] using (d_p_zero (k := k))
  | cons a w =>
    rw [rev_diff]
    cases w with
    | nil =>
      rw [first,rev_left,show [a] = []++[a] by rfl,last_apply,map_smul,rev_right]
      simpa [deg,sgn,inside,back] using unary (k := k) a
    | cons b w =>
      rw [rev_first,rev_last,rev_inside,q_head,List.length_cons]
      have hb := binary (k := k) a b w.length
      by_cases he : b%2=0
      · simp only [if_pos he,zero_smul,add_zero] at hb ⊢
        have hh := congrArg (fun x : P k => (q w : k) • x) hb
        simp only [smul_zero,smul_add] at hh
        exact hh.trans (by abel)
      · simp only [if_neg he] at hb ⊢
        rw [hb,smul_add,smul_add]; abel

#print axioms rev_chain
#print axioms rev_last
end HigherReconstruction.AbsoluteFixture.Shuffle.Reverse
