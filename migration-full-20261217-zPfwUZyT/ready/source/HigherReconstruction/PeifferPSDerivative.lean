import Mathlib.RingTheory.PowerSeries.Basic

/-! # Bare power-series derivations: the outside variable
The Leibniz defect is multiplied by X after dropping one constant
coefficient, hence vanishes at each coefficient by ordinary induction. -/
noncomputable section
namespace HigherReconstruction.SeriesRing
open PowerSeries
universe u
variable {D : Type u} [CommRing D]

structure Diff (D : Type u) [CommRing D] extends D →+ D where
  prod : ∀ x y, toAddMonoidHom (x*y) = toAddMonoidHom x * y + x * toAddMonoidHom y

namespace Diff
def op (D : Type u) [CommRing D] : PowerSeries D →+ PowerSeries D where
  toFun f := PowerSeries.mk fun i => ((i+1:ℕ):D) * coeff (i+1) f
  map_zero' := by
    ext i
    rw [coeff_mk,map_zero,mul_zero,map_zero]
  map_add' := by
    intro f g
    ext i
    rw [map_add,coeff_mk,coeff_mk,coeff_mk,map_add,mul_add]

theorem op_coeff (f : PowerSeries D) (n : ℕ) :
    coeff n (op D f) = ((n+1:ℕ):D) * coeff (n+1) f :=
  coeff_mk n (fun i => ((i+1:ℕ):D) * coeff (i+1) f)

theorem op_const (x : D) : op D (C x) = 0 := by
  ext i
  rw [op_coeff,coeff_C,if_neg (Nat.succ_ne_zero i),mul_zero,map_zero]

theorem op_cmul (x : D) (f : PowerSeries D) : op D (C x*f) = C x * op D f := by
  ext i
  rw [op_coeff,coeff_C_mul,coeff_C_mul,op_coeff,mul_left_comm]

theorem op_shift (f : PowerSeries D) : op D (X*f) = f + X * op D f := by
  ext i
  rw [op_coeff,coeff_succ_X_mul,map_add]
  cases i with
  | zero => rw [coeff_zero_X_mul,add_zero,Nat.cast_one,one_mul]
  | succ i =>
    rw [coeff_succ_X_mul,op_coeff,Nat.cast_succ (i+1),add_mul,one_mul,add_comm]

def defect (f g : PowerSeries D) := op D (f*g) - (op D f*g+f*op D g)

theorem drop (f g : PowerSeries D) (d : D) :
    defect (X*f+C d) g = X * defect f g := by
  unfold defect
  rw [add_mul,map_add,map_add,op_const,add_zero,mul_assoc,op_shift,
    op_shift,op_cmul,add_mul,add_mul,mul_assoc,mul_assoc,mul_sub,mul_add]
  abel

theorem vanish (n : ℕ) (g : PowerSeries D) : ∀ f, coeff n (defect f g) = 0 := by
  induction n with
  | zero =>
    intro f
    rw [eq_X_mul_shift_add_const f,drop,coeff_zero_X_mul]
  | succ n ih =>
    intro f
    rw [eq_X_mul_shift_add_const f,drop,coeff_succ_X_mul,ih]

def outside (D : Type u) [CommRing D] : Diff (PowerSeries D) where
  toAddMonoidHom := op D
  prod f g := sub_eq_zero.mp (show defect f g = 0 by
    ext i
    rw [vanish,map_zero])

theorem outside_X : (outside D).toAddMonoidHom X = 1 := by
  change op D X=1
  have e := op_shift (1 : PowerSeries D)
  rw [mul_one,← map_one C,op_const,mul_zero,add_zero,map_one] at e
  exact e

theorem outside_C (a : D) : (outside D).toAddMonoidHom (C a) = 0 := op_const a

#print axioms outside
end Diff
end HigherReconstruction.SeriesRing
