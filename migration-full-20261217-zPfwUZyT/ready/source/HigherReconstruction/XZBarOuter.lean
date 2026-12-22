import HigherReconstruction.XZReverseBimodule

/-!
# Outer bimodule algebra of the suspended normalized bar

The differential respects both actions, including the graded-opposite sign.
-/
noncomputable section
namespace HigherReconstruction.AbsoluteFixture.Shuffle.Reverse
open Finsupp XZ
universe u
variable {k : Type u} [Field k]

@[elab_as_elim] theorem induction_outer {motive : Outer k → Prop} (v : Outer k)
    (zero : motive 0)
    (add : ∀ x y, motive x → motive y → motive (x+y))
    (smul : ∀ (a : k) x, motive x → motive (a • x))
    (base : ∀ a w b, motive (elem a w b)) : motive v := by
  induction v using Finsupp.induction_linear with
  | zero => exact zero
  | add x y hx hy => exact add x y hx hy
  | single p c =>
    rcases p with ⟨a,w,b⟩
    simpa [elem,smul_single] using smul c _ (base a w b)

@[simp] theorem mu_zero (a : ℤ) : mu k a 0 = 1 := by simp [mu,gradedMul]
@[simp] theorem zero_mu (a : ℤ) : mu k 0 a = 1 := by simp [mu,gradedMul]
theorem mu_assoc (a b c : ℤ) : mu k b c * mu k a (b+c) = mu k a b * mu k (a+b) c := by
  by_cases ha : a%2=0 <;> by_cases hb : b%2=0 <;> by_cases hc : c%2=0 <;>
    simp [mu,gradedMul,ha,hb,hc,sum_parity]

@[simp] theorem zero_sgn : sgn k 0 = 1 := by simp [sgn]
@[simp] theorem sgn_square (a : ℤ) : sgn k a * sgn k a = 1 := by unfold sgn;split <;> simp
@[simp] theorem sgn_twice (a : ℤ) (x : Outer k) : sgn k a • sgn k a • x = x := by
  rw [smul_smul,sgn_square,one_smul]

@[simp] theorem ol_zero (v : Outer k) : ol 0 v = v := by
  induction v using induction_outer with
  | zero => simp
  | add _ _ h h' => simp [h,h']
  | smul _ _ h => simp [h]
  | base a w b => simp
@[simp] theorem ort_zero (v : Outer k) : ort 0 v = v := by
  induction v using induction_outer with
  | zero => simp
  | add _ _ h h' => simp [h,h']
  | smul _ _ h => simp [h]
  | base a w b => simp

theorem ol_mul (a b : ℤ) (v : Outer k) :
    ol a (ol b v) = mu k a b • ol (a+b) v := by
  induction v using induction_outer with
  | zero => simp
  | add _ _ h h' => simp only [map_add,h,h',smul_add]
  | smul r _ h => rw [map_smul,map_smul,map_smul,h,smul_comm]
  | base p w r => simp [smul_smul,mu_assoc,add_assoc]

theorem ort_mul (a b : ℤ) (v : Outer k) :
    ort a (ort b v) = mu k a b • ort (a+b) v := by
  induction v using induction_outer with
  | zero => simp
  | add _ _ h h' => simp only [map_add,h,h',smul_add]
  | smul r _ h => rw [map_smul,map_smul,map_smul,h,smul_comm]
  | base p w r =>
    simp only [ort_elem,map_smul,add_assoc,smul_smul,add_mul,sgn_sum]
    congr 1
    linear_combination (sgn k (a*p) * sgn k (b*p)) * mu_assoc (k := k) a b r

theorem ort_ol (a b : ℤ) (v : Outer k) :
    ort a (ol b v) = sgn k (a*b) • ol b (ort a v) := by
  induction v using induction_outer with
  | zero => simp
  | add _ _ h h' => simp only [map_add,h,h',smul_add]
  | smul r _ h => rw [map_smul,map_smul,map_smul,map_smul,h,smul_comm]
  | base p w r =>
    simp only [ol_elem,ort_elem,map_smul,smul_smul,mul_add,sgn_sum]
    congr 1;ring

theorem ol_diff (a : ℤ) (v : Outer k) :
    barDiff (ol a v) = sgn k a • ol a (barDiff v) := by
  induction v using induction_outer with
  | zero => simp
  | add _ _ h h' => simp only [map_add,h,h',smul_add]
  | smul r _ h => rw [map_smul,map_smul,map_smul,map_smul,h,smul_comm]
  | base p w r =>
    simp only [ol_elem,barDiff_elem,map_smul,ol_mul,sgn_sum,smul_smul]
    congr 1;ring

theorem ort_diff (a : ℤ) (v : Outer k) :
    barDiff (ort a v) = sgn k a • ort a (barDiff v) := by
  induction v using induction_outer with
  | zero => simp
  | add _ _ h h' => simp only [map_add,h,h',smul_add]
  | smul r _ h => rw [map_smul,map_smul,map_smul,map_smul,h,smul_comm]
  | base p w r =>
    simp only [ort_elem,barDiff_elem,map_smul,ort_ol,ort_mul,sgn_sum,smul_smul]
    congr 1;ring

#print axioms ol_mul
#print axioms ort_mul
#print axioms ort_ol
#print axioms ol_diff
#print axioms ort_diff
end HigherReconstruction.AbsoluteFixture.Shuffle.Reverse
