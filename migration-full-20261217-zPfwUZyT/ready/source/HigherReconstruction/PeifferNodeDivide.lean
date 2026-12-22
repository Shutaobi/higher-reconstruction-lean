import HigherReconstruction.PeifferNodeReflection

/-! # Division by the quadratic w²−uv in formal series

No Weierstrass preparation is used. Solve recursively in u-degree for
the quotient q: q_n = f_{n+2}+uv q_{n+2}. The recurrence uniquely
defines a formal series even when f has unbounded w-degree.
-/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node.Division
open PowerSeries
universe u
variable {D : Type u} [CommRing D] (v : D)

abbrev P (D : Type u) [CommRing D] := PowerSeries (PowerSeries D)
def uv : PowerSeries D := X * C v
def relation : P D := X*X-C (uv v)

def row (f : P D) : ℕ → ℕ → D
  | 0,n => coeff 0 (coeff (n+2) f)
  | i+1,n => coeff (i+1) (coeff (n+2) f) + v*row f i (n+2)

def quotient (f : P D) : P D := mk fun n => mk fun i => row v f i n

theorem recurrence (f : P D) (n : ℕ) :
    coeff n (quotient v f) = coeff (n+2) f + uv v*coeff (n+2) (quotient v f) := by
  ext i : 1
  rw [quotient,coeff_mk,coeff_mk,map_add,coeff_mk,uv,mul_assoc]
  cases i with
  | zero => rw [row,coeff_zero_X_mul,add_zero]
  | succ i => rw [row,coeff_succ_X_mul,coeff_C_mul,coeff_mk]

theorem high (q : P D) (n : ℕ) : coeff (n+2) (relation v*q) =
    coeff n q - uv v * coeff (n+2) q := by
  rw [relation,sub_mul,map_sub,mul_assoc,coeff_succ_X_mul,coeff_succ_X_mul,coeff_C_mul]

theorem low (f : P D) (n : ℕ) :
    coeff (n+2) (f - relation v * quotient v f) = 0 := by
  rw [map_sub,high,recurrence v f n,add_sub_cancel_right,sub_self]

def form (x y : PowerSeries D) : P D := C x + X*C y

theorem zero_form (x y : PowerSeries D) : coeff 0 (form x y) = x := by
  rw [form,map_add,coeff_zero_X_mul,coeff_zero_C,add_zero]

theorem one_form (x y : PowerSeries D) : coeff 1 (form x y) = y := by
  rw [form,map_add,coeff_succ_X_mul,coeff_zero_C,coeff_C,if_neg (by decide),zero_add]

theorem high_form (x y : PowerSeries D) (n : ℕ) : coeff (n+2) (form x y) = 0 := by
  rw [form,map_add,coeff_succ_X_mul,coeff_C,coeff_C,if_neg (by omega),
    if_neg (by omega),add_zero]

theorem divide (f : P D) :
    ∃ x y : PowerSeries D, ∃ q, f = form x y+relation v*q := by
  let g := f-relation v*quotient v f
  refine ⟨coeff 0 g,coeff 1 g,quotient v f,?_⟩
  apply sub_eq_iff_eq_add.mp
  change g = form _ _
  ext n : 1
  match n with
  | 0 => rw [zero_form]
  | 1 => rw [one_form]
  | n+2 => rw [high_form]; exact low v f n

theorem rigid (q : P D) (h : ∀ n, coeff (n+2) (relation v*q)=0) : q=0 := by
  have e (n : ℕ) : coeff n q = X*(C v*coeff (n+2) q) := by
    have g := h n
    rw [high,uv,mul_assoc] at g
    exact sub_eq_zero.mp g
  have b (i n : ℕ) : coeff i (coeff n q) = 0 := by
    induction i generalizing n with
    | zero => rw [e,coeff_zero_X_mul]
    | succ i ih => rw [e,coeff_succ_X_mul,coeff_C_mul,ih,mul_zero]
  ext n i : 2
  rw [map_zero,map_zero,b]

#print axioms divide
#print axioms rigid
end HigherReconstruction.ResidueDual.Node.Division
