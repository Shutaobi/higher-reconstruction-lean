import HigherReconstruction.XZReverseDegree

/-!
# The graded left and right actions on every homogeneous small cell

Both actions here are actions of basis monomials, not merely their
images after augmentation.  Their Koszul commutation and the signs
of the chain differential are essential in extending the comparison.
-/

noncomputable section
namespace HigherReconstruction.AbsoluteFixture.Shuffle.Reverse
open Finsupp XZ
universe u
variable {k : Type u} [Field k]

def mu (k : Type u) [Field k] (a b : ℤ) : k := gradedMul a b 1 1

theorem mul_even (a b : ℤ) : (a*b)%2=0 ↔ a%2=0 ∨ b%2=0 := by
  rw [Int.mul_emod]
  rcases show a%2=0 ∨ a%2=1 by omega with ha|ha <;>
    rcases show b%2=0 ∨ b%2=1 by omega with hb|hb <;> simp [ha,hb]

theorem sgn_sum (a b : ℤ) : sgn k (a+b) = sgn k a * sgn k b := by
  by_cases ha : a%2=0 <;> by_cases hb : b%2=0 <;> simp [sgn,sum_parity,ha,hb]

theorem transW_B (m : ℤ) (w : W k) : B (transW m w) = transW m (B w) :=
  Finsupp.ext fun _ => trans_diff m _
theorem transW_lower (m : ℤ) (w : W k) :
    lower k (transW m w) = transW m (lower k w) := Finsupp.ext fun _ => rfl
theorem transP_d (m j : ℤ) (v : P k) : d j (transP m v) = transP m (d j v) := by
  by_cases hj : j%2=0 <;> simp [d,hj,transP_apply,d₀_apply,transW_lower,transW_B]

theorem actR_mul (a b j : ℤ) (v : P k) :
    actR a (j+b) (actR b j v) = mu k a b • actR (a+b) j v := by
  by_cases ha : a%2=0 <;> by_cases hb : b%2=0 <;> by_cases hj : j%2=0 <;>
    simp [actR,mu,gradedMul,ha,hb,hj,sum_parity,shiftE_apply,Prod.ext_iff]

set_option maxHeartbeats 800000 in
theorem actL_mul (a b j : ℤ) (v : P k) :
    actL a (j+b) (actL b j v) = mu k a b • actL (a+b) j v := by
  have h : (a+b)/2 = (a/2 + b/2) + (if a%2=0 ∨ b%2=0 then 0 else 1) := by
    split <;> omega
  by_cases ha : a%2=0 <;> by_cases hb : b%2=0 <;> by_cases hj : j%2=0 <;>
    simp [actL,mu,gradedMul,ha,hb,hj,sum_parity,shiftE_apply,shiftA,shiftA₀_apply,
      transP_apply,transW_mul,h,Prod.ext_iff]

theorem actRL (a b j : ℤ) (v : P k) :
    actR a (j+b) (actL b j v) = sgn k (a*b) • actL b (j+a) (actR a j v) := by
  by_cases ha : a%2=0 <;> by_cases hb : b%2=0 <;> by_cases hj : j%2=0 <;>
    simp [actL,actR,sgn,mul_even,ha,hb,hj,sum_parity,shiftE_apply,shiftA,shiftA₀_apply,
      transP_apply]

theorem minusP (x : P k) : (-1 : k) • x = -x := neg_one_smul k x

theorem actL_d (a j : ℤ) (v : P k) :
    d (j+a) (actL a j v) = sgn k a • actL a (j+1) (d j v) := by
  by_cases ha : a%2=0
  · have h : d (k := k) (j+a) = d j := by simp [d,ha,sum_parity]
    simp [actL,sgn,ha,h,transP_d]
  · have h : d (k := k) (j+a) = d (j+1) := by simp [d,ha,sum_parity]
    simp [actL,sgn,ha,h,d_E,d_A,transP_d,minusP]

theorem actR_d (a j : ℤ) (v : P k) :
    d (j+a) (actR a j v) = sgn k a • actR a (j+1) (d j v) := by
  by_cases ha : a%2=0
  · have h : d (k := k) (j+a) = d j := by simp [d,ha,sum_parity]
    simp [actR,sgn,ha,h]
  · have h : d (k := k) (j+a) = d (j+1) := by simp [d,ha,sum_parity]
    simp [actR,sgn,ha,h,d_E,minusP]

#print axioms actL_mul
#print axioms actR_mul
#print axioms actRL
#print axioms actL_d
#print axioms actR_d
end HigherReconstruction.AbsoluteFixture.Shuffle.Reverse
