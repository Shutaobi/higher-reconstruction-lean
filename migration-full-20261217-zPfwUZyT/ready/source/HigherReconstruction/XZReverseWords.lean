import HigherReconstruction.XZReverseTable

/-!
# Normalized word-level reverse map and its splitting on the shuffle

Only the first letter may have even parity, and the map kills every
word containing a scalar unit, including words with zero first letter.
-/

noncomputable section
namespace HigherReconstruction.AbsoluteFixture.Shuffle.Reverse
open Finsupp XZ
universe u
variable {k : Type u} [Field k]

def q (w : List ℤ) : k := av (fun _ => 1) w

@[simp] theorem q_nil : q (k := k) [] = 1 := by simp [q]
theorem q_head (a : ℤ) (w : List ℤ) :
    q (k := k) (a::w) = if a%2=0 then 0 else q w := av_head _ _ _
theorem q_tail (a : ℤ) (w : List ℤ) :
    q (k := k) (w++[a]) = if a%2=0 then 0 else q w := av_tail _ _ _
theorem parity_q (w : List ℤ) : deg w % 2 = 0 ∨ q (k := k) w = 0 := even_or_vanish _ _
@[simp] theorem q_run (n : ℕ) : q (k := k) (run n) = 1 := av_run _ _
@[simp] theorem q_ins (i j : ℕ) : q (k := k) (ins i j) = 0 := av_ins _ _ _

def back : List ℤ → P k
  | [] => genP 0
  | a::w => (q w : k) • M (k := k) a w.length

def rev : BW k →ₗ[k] P k := linearCombination k back
def outerRev : Outer k →ₗ[k] P k :=
  linearCombination k (fun x => actL x.1 (deg x.2.1 + x.2.2)
    (actR x.2.2 (deg x.2.1) (back x.2.1)))

@[simp] theorem rev_atom (w : List ℤ) : rev (atom (k := k) w) = back w := by
  simp [rev,atom]

theorem rev_normal (w : List ℤ) (hw : 0 ∈ w) : rev (atom (k := k) w) = 0 := by
  rw [rev_atom]
  cases w with
  | nil => cases hw
  | cons a w =>
    rcases List.mem_cons.mp hw with ha|he
    · subst a; simp [back]
    · have hn : ¬ ∀ a ∈ w, a%2≠0 := fun h => h 0 he rfl
      simp [back,q,av,hn]

theorem rev_p (n : ℕ) : rev (p (k := k) n) = genP n := by
  cases n with
  | zero => simp [p,back]
  | succ n => rw [p,rev_atom,run_front,back,q_run,M_one,one_smul]; simp [run]

theorem rev_ins (i j : ℕ) : rev (atom (k := k) (ins i j)) =
    if i=0 then genH j else 0 := by
  cases i with
  | zero =>
    change rev (atom (2::run j)) = _
    rw [rev_atom,back,q_run,one_smul,M_two]; simp [run]
  | succ i => simp [ins_front,back]

theorem rev_h (n : ℕ) : rev (h (k := k) n) = genH n := by
  cases n with
  | zero => simp [back]
  | succ n =>
    rw [h, Finset.Nat.sum_antidiagonal_succ, map_add,map_sum]
    simp only [rev_ins]; simp

theorem rev_inner (v : BW k) : outerRev (inner v) = rev v := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add _ _ ha hb => simp only [map_add,ha,hb]
  | single w x =>
    rw [show single w x = x • atom w by simp [atom,smul_single],map_smul,map_smul,map_smul]
    simp [outerRev,inner,atom,rev,actL,actR]

theorem rev_left (a : ℤ) (w : List ℤ) :
    outerRev (left a (atom (k := k) w)) = actL a (deg w) (back w) := by
  simp [outerRev,left,atom,actR]
theorem rev_right (a : ℤ) (w : List ℤ) :
    outerRev (right a (atom (k := k) w)) = actR a (deg w) (back w) := by
  simp [outerRev,right,atom,actL]

theorem rev_merge (a b : ℤ) (w : List ℤ) :
    rev (merge (k := k) a b w) =
      (q w : k) • gradedMul a b (1 : k) 1 • M (k := k) (a+b) w.length := by
  by_cases ha : a+b=0
  · simp [merge,ha]
  · rw [merge,if_neg ha,map_smul,rev_atom,back,smul_comm]

def nextV (c : ℕ → P k) (n : ℕ) := c (n+1)
def va (c : ℕ → P k) (w : List ℤ) : P k :=
  if ∀ a ∈ w, a%2 ≠ 0 then c w.length else 0
def vord (c : ℕ → P k) : BW k →ₗ[k] P k := linearCombination k (va c)

@[simp] theorem vord_atom (c : ℕ → P k) (w : List ℤ) : vord c (atom w) = va c w := by
  simp [vord,atom]

theorem va_head (c : ℕ → P k) (a : ℤ) (w : List ℤ) :
    va c (a::w) = if a%2=0 then 0 else va (nextV c) w := by
  by_cases h : a%2=0 <;> simp [va,nextV,h]
theorem vord_pref (c : ℕ → P k) (a : ℤ) (x : BW k) :
    vord c (pref a x) = if a%2=0 then 0 else vord (nextV c) x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add _ _ h h' => simp only [map_add,h,h']; split <;> simp
  | single w b =>
    rw [show single w b = b • atom w by simp [atom,smul_single]]
    by_cases h : a%2=0 <;> simp [va_head,h]

theorem vord_merge (c : ℕ → P k) (a b : ℤ) (w : List ℤ) :
    vord c (merge a b w) =
      if (a+b)%2=0 then 0 else va (nextV c) w := by
  by_cases h : (a+b)%2=0
  · by_cases hs : a+b=0 <;> simp [merge,va_head,h,hs]
  · have hn : a+b ≠ 0 := by omega
    have h' : a%2=0 ∨ b%2=0 := by omega
    simp [merge,va_head,gradedMul,hn,h,h']

theorem vord_inside (c : ℕ → P k) (a : ℤ) (w : List ℤ) :
    vord c (inside (a::w)) = va c (a::w).dropLast - va c w := by
  induction w generalizing a c with
  | nil => simp [inside]
  | cons b w ih =>
    rw [inside,map_smul,map_add,vord_merge,vord_pref,ih (nextV c) b, List.dropLast_cons₂,
      va_head,va_head,sign_prev]
    by_cases ha : a%2=0 <;> by_cases hb : b%2=0 <;> simp [ha,hb,sum_parity]
    exact neg_one_smul k (va (nextV c) w)


theorem va_M (a : ℤ) (w : List ℤ) :
    va (M (k := k) a) w = q (k := k) w • M a w.length := by
  simp only [va,q,av]; split <;> simp

theorem rev_pref (a : ℤ) (v : BW k) :
    rev (pref a v) = vord (M a) v := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add _ _ hx hy => simp only [map_add,hx,hy]
  | single w c =>
    rw [show single w c = c • atom w by simp [atom,smul_single]]
    simp [back,va_M]

theorem rev_pref_inside (a b : ℤ) (w : List ℤ) :
    rev (pref a (inside (k := k) (b::w))) =
      (q (k := k) (b::w).dropLast - q w) • M a w.length := by
  rw [rev_pref,vord_inside,va_M,va_M]
  simp only [List.length_dropLast,List.length_cons,Nat.add_sub_cancel]
  exact (sub_smul (q (k := k) (b::w).dropLast) (q w) (M (k := k) a w.length)).symm

#print axioms rev_normal
#print axioms rev_p
#print axioms rev_h
end HigherReconstruction.AbsoluteFixture.Shuffle.Reverse
