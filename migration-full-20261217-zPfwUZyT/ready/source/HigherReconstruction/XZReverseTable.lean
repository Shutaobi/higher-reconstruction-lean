import HigherReconstruction.XZReverseLaurent

/-!
# The two Alexander–Whitney columns

The Laurent factor keeps at most the leading letter. Every letter
in the remaining suffix must be odd.  For an odd leading letter,
the term −e_L·G·η is essential for the differential to commute.
-/

noncomputable section
namespace HigherReconstruction.AbsoluteFixture.Shuffle.Reverse
open Finsupp XZ
universe u
variable {k : Type u} [Field k]

def M (a : ℤ) (n : ℕ) : P k :=
  if a%2=0 then (0,0,gap (a/2) n,0)
  else (cell (n+1),0,-gap (a/2) n,-gap (a/2) n)

@[simp] theorem M_zero (n : ℕ) : M (k := k) 0 n = 0 := by
  simp [M,Prod.ext_iff]
@[simp] theorem M_one (n : ℕ) : M (k := k) 1 n = genP (n+1) := by
  simp [M,genP]
@[simp] theorem M_two (n : ℕ) : M (k := k) 2 n = genH n := by
  simp [M,genH]

theorem unary (a : ℤ) :
    d (a-1) (M (k := k) a 0) = actL a 0 (genP 0) - actR a 0 (genP 0) := by
  by_cases ha : a%2=0 <;>
    simp [M,d,d₀_apply,genP,actL,actR,shiftE_apply,shiftA,shiftA₀_apply,
      transP_apply,B_gap,prev,ha,Prod.ext_iff]

set_option maxHeartbeats 900000 in
theorem binary (a b : ℤ) (n : ℕ) :
    (if b%2=0 then 0 else d (a-1) (M (k := k) a (n+1))) =
      actL a (b-1) (M b n) + sgn k (a-1) •
        (gradedMul a b (1 : k) 1 • M (a+b) n - M a n) +
        (if b%2=0 then 0 else sgn k (a-1) • M a n - shiftE (a-1) (M a n)) := by
  by_cases ha : a%2=0 <;> by_cases hb : b%2=0
  all_goals
    have h : (a+b)/2 = (a/2 + b/2) + (if a%2=0 ∨ b%2=0 then 0 else 1) := by
      split <;> omega
    simp [M,actL,shiftE_apply,shiftA,shiftA₀_apply,d,d₀_apply,transP_apply,prev,sign_prev,
      gradedMul,sum_parity,ha,hb,h,gap_sum,B_gap,Prod.ext_iff]
    all_goals repeat' constructor
    all_goals abel

#print axioms unary
#print axioms binary
end HigherReconstruction.AbsoluteFixture.Shuffle.Reverse
