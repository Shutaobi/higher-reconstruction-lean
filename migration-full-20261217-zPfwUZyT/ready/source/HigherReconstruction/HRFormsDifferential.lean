import HigherReconstruction.HRFormsSimplex
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases

/-! De Rham differential on the presented barycentric polynomial forms.
The triangular matrix construction checks descent through all relations
before extracting the signed derivation and its parity involution. -/
noncomputable section
namespace HigherReconstruction.HRForms
open Finset
variable {k : Type} [Field k] {n m : ℕ}
set_option maxHeartbeats 900000

private theorem form_neg_mul (a b : Forms k n) : -a*b = -(a*b) := neg_mul a b
private theorem form_mul_neg (a b : Forms k n) : a*(-b) = -(a*b) := mul_neg a b

abbrev Two (k : Type) [Field k] (n : ℕ) := Matrix (Fin 2) (Fin 2) (Forms k n)
def tile (k : Type) [Field k] (i : Fin (n+1)) (b : Bool) : Two k n :=
  if b then !![-x k i true,0;0,x k i true] else !![x k i false,x k i true;0,x k i false]

theorem tile_ok (k : Type) [Field k] (n : ℕ) : Admissible (tile k (n:=n)) where
  tt i j := by
    apply Matrix.ext
    intro a b
    fin_cases a <;> fin_cases b <;> simp [tile,Matrix.mul_apply,Fin.sum_univ_two,tt k i j,td k i j,td k j i,add_comm]
  td i j := by
    apply Matrix.ext
    intro a b
    fin_cases a <;> fin_cases b <;> simp [tile,Matrix.mul_apply,Fin.sum_univ_two,td k i j,dd k i j,form_neg_mul,form_mul_neg]
  dd i j := by
    apply Matrix.ext
    intro a b
    fin_cases a <;> fin_cases b <;> simp [tile,Matrix.mul_apply,Fin.sum_univ_two,dd k i j,form_neg_mul,form_mul_neg]
  sumT := by
    apply Matrix.ext
    intro a b
    fin_cases a <;> fin_cases b <;> simp [tile,Matrix.sum_apply,sumT,sumD]
  sumD := by
    apply Matrix.ext
    intro a b
    fin_cases a <;> fin_cases b <;> simp [tile,Matrix.sum_apply,sumD]

def jet (k : Type) [Field k] (n : ℕ) : Forms k n →ₐ[k] Two k n :=
  descend (tile k) (tile_ok k n)

@[simp] theorem jet_x (k : Type) [Field k] (i : Fin (n+1)) (b : Bool) :
    jet k n (x k i b) = tile k i b := descend_x _ _ _ _

theorem jet_bot (z : Forms k n) : jet k n z 1 0 = 0 ∧ jet k n z 1 1 = z := by
  refine generate (P:=fun z => jet k n z 1 0 = 0 ∧ jet k n z 1 1 = z) ?_ ?_ ?_ ?_ z
  · intro a
    simp [Algebra.algebraMap_eq_smul_one]
  · intro i b
    cases b <;> simp [tile]
  · intro a b ha hb
    simp [Matrix.mul_apply,Fin.sum_univ_two,ha.1,ha.2,hb.1,hb.2]
  · intro a b ha hb
    simp [ha.1,ha.2,hb.1,hb.2]

def d (k : Type) [Field k] (n : ℕ) : Module.End k (Forms k n) :=
  (Matrix.entryLinearMap k (Forms k n) (0 : Fin 2) (1 : Fin 2)).comp (jet k n).toLinearMap

def parity (k : Type) [Field k] (n : ℕ) : Module.End k (Forms k n) :=
  (Matrix.entryLinearMap k (Forms k n) (0 : Fin 2) (0 : Fin 2)).comp (jet k n).toLinearMap

theorem d_val (z : Forms k n) : d k n z = jet k n z 0 1 := rfl
theorem parity_val (z : Forms k n) : parity k n z = jet k n z 0 0 := rfl

theorem d_mul (u v : Forms k n) :
    d k n (u*v) = d k n u * v + parity k n u * d k n v := by
  simp [d_val,parity_val,Matrix.mul_apply,Fin.sum_univ_two,(jet_bot v).2,add_comm]

theorem parity_mul (u v : Forms k n) :
    parity k n (u*v) = parity k n u * parity k n v := by
  simp [parity_val,Matrix.mul_apply,Fin.sum_univ_two,(jet_bot v).1]

@[simp] theorem d_c (a : k) : d k n (algebraMap k (Forms k n) a) = 0 := by
  simp [d_val,Algebra.algebraMap_eq_smul_one]

@[simp] theorem parity_c (a : k) :
    parity k n (algebraMap k (Forms k n) a) = algebraMap k (Forms k n) a := by
  simp [parity_val,Algebra.algebraMap_eq_smul_one]

variable (k)
@[simp] theorem d_t (i : Fin (n+1)) : d k n (x k i false) = x k i true := by
  simp [d_val,tile]

@[simp] theorem d_dt (i : Fin (n+1)) : d k n (x k i true) = 0 := by
  simp [d_val,tile]

@[simp] theorem parity_t (i : Fin (n+1)) : parity k n (x k i false) = x k i false := by
  simp [parity_val,tile]

@[simp] theorem parity_dt (i : Fin (n+1)) : parity k n (x k i true) = -x k i true := by
  simp [parity_val,tile]

theorem parity_square (z : Forms k n) : parity k n (parity k n z) = z := by
  refine generate (P:=fun z => parity k n (parity k n z) = z) ?_ ?_ ?_ ?_ z
  · intro a; simp
  · intro i b; cases b <;> simp
  · intro u v hu hv; rw [parity_mul,parity_mul,hu,hv]
  · intro u v hu hv; rw [map_add,map_add,hu,hv]

theorem parity_d (z : Forms k n) : parity k n (d k n z) = -(d k n (parity k n z)) := by
  refine generate (P:=fun z => parity k n (d k n z) = -(d k n (parity k n z))) ?_ ?_ ?_ ?_ z
  · intro a; simp
  · intro i b; cases b <;> simp
  · intro u v hu hv
    simp only [d_mul,map_add,parity_mul,hu,hv,form_neg_mul,form_mul_neg,neg_add]
  · intro u v hu hv; simp only [map_add,hu,hv,neg_add]

theorem d_square (z : Forms k n) : d k n (d k n z) = 0 := by
  refine generate (P:=fun z => d k n (d k n z) = 0) ?_ ?_ ?_ ?_ z
  · intro a; simp
  · intro i b; cases b <;> simp
  · intro u v hu hv
    rw [d_mul,map_add,d_mul,d_mul,hu,hv,parity_d,form_neg_mul,zero_mul,mul_zero,zero_add,add_zero,neg_add_cancel]
  · intro u v hu hv; simp [hu,hv]

variable (θ : Fin (m+1) → Fin (n+1))
theorem pull_parity (z : Forms k n) :
    pull k θ (parity k n z) = parity k m (pull k θ z) := by
  refine generate (P:=fun z => pull k θ (parity k n z) = parity k m (pull k θ z)) ?_ ?_ ?_ ?_ z
  · intro a; simp
  · intro i b
    cases b <;> simp [fiber,← sum_filter]
  · intro u v hu hv; simp only [parity_mul,map_mul,hu,hv]
  · intro u v hu hv; simp only [map_add,hu,hv]

theorem pull_d (z : Forms k n) : pull k θ (d k n z) = d k m (pull k θ z) := by
  refine generate (P:=fun z => pull k θ (d k n z) = d k m (pull k θ z)) ?_ ?_ ?_ ?_ z
  · intro a; simp
  · intro i b
    cases b <;> simp [fiber,← sum_filter]
  · intro u v hu hv; simp only [d_mul,map_add,map_mul,hu,hv,pull_parity]
  · intro u v hu hv; simp only [map_add,hu,hv]

#print axioms d_mul
#print axioms d_square
#print axioms pull_d
#print axioms pull_parity
#print axioms parity_d
end HigherReconstruction.HRForms
