import HigherReconstruction.D5GeoCritical
import Mathlib.RingTheory.MvPowerSeries.Inverse

/-!
# A square root of a translated coordinate

An elementary triangular recurrence, valid in every characteristic
other than two. No algebraic closure theorem or formal implicit
function theorem enters the local change of variables.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry

open GenericDoubleRoot
variable {K : Type*} [Field K] [CharZero K] {L : Type*} [Field L]

namespace Lift
open PowerSeries
variable (b : L)

/-- The coefficients of the tail (√(b²+X)−b)/X. -/
def terms : ℕ → L
 | 0 => (2*b)⁻¹
 | n + 1 => -(∑ p ∈ (Finset.antidiagonal n).attach,
                terms p.val.1 * terms p.val.2) / (2*b)
termination_by n => n
decreasing_by
  all_goals
    have e := Finset.mem_antidiagonal.mp p.property
    omega

def tail : PowerSeries L := mk (terms b)

theorem recursion (hb : (2:L)*b ≠ 0) :
    C (2*b) * tail b + X * (tail b * tail b) = 1 := by
  apply PowerSeries.ext
  rintro (_|n)
  · simp only [coeff_zero_eq_constantCoeff_apply, map_add, map_mul, constantCoeff_C,
      constantCoeff_X, zero_mul, add_zero, map_one, tail, constantCoeff_mk]
    rw [terms,mul_inv_cancel₀ hb]
  · rw [map_add,coeff_C_mul,coeff_succ_X_mul,coeff_mul,coeff_one,if_neg n.succ_ne_zero]
    simp only [tail,coeff_mk]
    rw [terms,Finset.sum_attach (Finset.antidiagonal n) (fun p => terms b p.1 * terms b p.2)]
    rw [mul_div_cancel₀ _ hb,neg_add_cancel]

def root : PowerSeries L := C b + X * tail b

theorem root_square (hb : (2:L)*b ≠ 0) :
    root b ^ 2 = C (b^2) + X := by
  have h := recursion b hb
  rw [map_mul,map_ofNat] at h
  rw [root,map_pow]
  calc
    _ = C b ^ 2 + X * (2 * C b * tail b + X * (tail b * tail b)) := by ring
    _ = _ := by rw [h,mul_one]

end Lift

end HigherReconstruction.D5Contact.Formal.Geometry
