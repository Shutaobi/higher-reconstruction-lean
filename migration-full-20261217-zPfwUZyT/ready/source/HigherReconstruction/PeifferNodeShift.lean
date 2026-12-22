import HigherReconstruction.PeifferResidue
import HigherReconstruction.FixedPhi

/-! # Solving the first-slot equation for ordinary algebraic cochains
No continuity of any law in its arguments is used: the nth coefficient
of the answer asks only for n+1 values of the supplied bilinear function.
-/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node
open PowerSeries FixedPhi
universe u
variable {k M D : Type u} [Field k] [AddCommGroup M] [Module k M]
  [CommRing D] [Module D M] [SMulCommClass D k M]


theorem x_succ (n : ℕ) (a : O k) : coeff (n+1) (X * a) = coeff n a := by
  rw [mul_comm,← pow_one (X : O k),coeff_mul_X_pow]

theorem x_zero (a : O k) : coeff 0 (X * a) = 0 := by
  rw [mul_comm,← pow_one (X : O k),coeff_mul_X_pow']
  simp

theorem tail_X (a : O k) : tail (X * a) = a := by
  apply PowerSeries.ext
  intro n
  rw [tail,coeff_mk,x_succ]

theorem tail_one : tail (1:O k) = 0 := by
  apply PowerSeries.ext
  intro n
  simp [tail]

theorem tail_add (a b : O k) : tail (a+b) = tail a + tail b := by
  apply PowerSeries.ext
  intro n
  simp [tail]

theorem tail_smul (r : k) (a : O k) : tail (r • a) = r • tail a := by
  apply PowerSeries.ext
  intro n
  simp [tail]

theorem expand (a : O k) : a = coeff 0 a • (1:O k) + X * tail a := by
  rw [PowerSeries.smul_eq_C_mul,mul_one,mul_comm X]
  exact split_series a

variable (f : O k → O k → O k)

def partAt : ℕ → O k → O k → k
  | 0,x,y => -coeff 0 (f (tail x) y)
  | n+1,x,y => partAt n (tail x) y - coeff (n+1) (f (tail x) y)

def solve (x y : O k) : O k := PowerSeries.mk fun n => partAt f n x y

theorem recurrence (x y : O k) : solve f (X*x) y = X * solve f x y - f x y := by
  apply PowerSeries.ext
  intro n
  cases n with
  | zero => rw [map_sub,x_zero,zero_sub,solve,coeff_mk,partAt,tail_X]
  | succ n => rw [map_sub,x_succ,solve,solve,coeff_mk,coeff_mk,partAt,tail_X]

variable (h : FixedPhi.Normal2 k f)
include h

theorem solve_normal : Normal2 k (solve f) := by
  have z (y : O k) : f 0 y = 0 := by simpa using h.smul1 0 1 y
  constructor
  · intro a b c
    apply PowerSeries.ext
    intro n
    simp only [solve,map_add,coeff_mk]
    induction n generalizing a b with
    | zero => rw [partAt,partAt,partAt,tail_add,h.add1,map_add]; abel
    | succ n ih => rw [partAt,partAt,partAt,tail_add,h.add1,map_add,ih]; abel
  · intro a b c
    apply PowerSeries.ext
    intro n
    simp only [solve,map_add,coeff_mk]
    induction n generalizing a with
    | zero => rw [partAt,partAt,partAt,h.add2,map_add]; abel
    | succ n ih => rw [partAt,partAt,partAt,h.add2,map_add,ih]; abel
  · intro r a b
    apply PowerSeries.ext
    intro n
    simp only [solve,map_smul,coeff_mk]
    induction n generalizing a with
    | zero => rw [partAt,partAt,tail_smul,h.smul1,map_smul,smul_neg]
    | succ n ih => rw [partAt,partAt,tail_smul,h.smul1,map_smul,ih,smul_sub]
  · intro r a b
    apply PowerSeries.ext
    intro n
    simp only [solve,map_smul,coeff_mk]
    induction n generalizing a with
    | zero => rw [partAt,partAt,h.smul2,map_smul,smul_neg]
    | succ n ih => rw [partAt,partAt,h.smul2,map_smul,ih,smul_sub]
  · intro y
    have zero (n : ℕ) (a : O k) (e : tail a = 0) : partAt f n a y = 0 := by
      induction n generalizing a with
      | zero => simp only [partAt,e,z,map_zero,neg_zero]
      | succ n ih =>
        have tz : tail (0:O k) = 0 := by simpa using tail_smul (0:k) 1
        simp only [partAt,e,z,map_zero,ih _ tz,sub_zero]
    apply PowerSeries.ext
    intro n
    rw [solve,coeff_mk,map_zero]
    exact zero n 1 tail_one
  · intro a
    apply PowerSeries.ext
    intro n
    rw [solve,coeff_mk,map_zero]
    induction n generalizing a with
    | zero => simp [partAt,h.one2]
    | succ n ih => simp [partAt,h.one2,ih]

#print axioms solve_normal
#print axioms recurrence
end HigherReconstruction.ResidueDual.Node

