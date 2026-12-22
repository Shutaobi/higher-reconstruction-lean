import HigherReconstruction.XZBarNormalize

/-!
# Extension of arbitrary homogeneous functionals to both bar actions

The equations depend on the degree of the functional.  No finite
support requirement on the family of input words is introduced.
-/

noncomputable section
namespace HigherReconstruction.AbsoluteFixture.Shuffle.Reverse
open Finsupp XZ
universe u
variable {k : Type u} [Field k]

theorem graded_coeff (a b : ℤ) (c : k) :
    gradedMul a b (1 : k) c = mu k a b * c := by
  unfold mu gradedMul;split <;> simp

theorem eval_elem (t : ℤ) (f : Functional k) (p : ℤ) (w : List ℤ) (r : ℤ) :
    applyOuter t f (elem p w r) =
      sgn k (t*(p+r)) * mu k p r * mu k (p+r) (deg w+t) * f (atom w) := by
  simp only [applyOuter,elem,linearCombination_single,one_smul,graded_coeff]
  have h := mu_assoc (k := k) p r (deg w+t)
  linear_combination sgn k (t*(p+r)) * f (atom w) * h

theorem eval_cell (t : ℤ) (f : Functional k) (w : List ℤ) :
    applyOuter t f (unitCell w) = f (atom w) := by simp [unitCell,eval_elem]

theorem eval_N (t : ℤ) {f : Functional k} (hf : Normalized f) (v : Outer k) :
    applyOuter t f (N v) = applyOuter t f v := by
  induction v using induction_outer with
  | zero => simp
  | add _ _ h h' => simp only [map_add,h,h']
  | smul c _ h => simp only [map_smul,h]
  | base p w r =>
    rw [N_elem]
    split
    · rename_i hw;rw [map_zero,eval_elem,hf _ hw,mul_zero]
    · rfl

theorem normalized_barD (t : ℤ) {f : Functional k} (hf : Normalized f) :
    Normalized (barD t f) := by
  intro w hw
  rw [barD_apply,← eval_N _ hf,N_diff_dirty _ hw,map_zero,mul_zero]

theorem eval_left (t : ℤ) (f : Functional k) (a : ℤ) {i : ℤ} {v : Outer k} (hv : Gr outerDeg i v) :
    applyOuter t f (ol a v) = sgn k (t*a) * mu k a (i+t) * applyOuter t f v := by
  induction hv with
  | zero => simp
  | add _ _ h h' => simp only [map_add,h,h',mul_add]
  | smul c _ h =>
    rw [map_smul,map_smul,map_smul,h,smul_eq_mul,smul_eq_mul];ring
  | basis x h =>
    rcases x with ⟨p,w,r⟩
    change applyOuter t f (ol a (elem p w r)) = _ * applyOuter t f (elem p w r)
    have hi : i+t=p+r+(deg w+t) := by simp [outerDeg] at h;omega
    rw [ol_elem,map_smul,smul_eq_mul,eval_elem,eval_elem,hi,add_assoc a p r,
       mul_add t a (p+r),sgn_sum]
    have h₁ := mu_assoc (k := k) a p r
    have h₂ := mu_assoc (k := k) a (p+r) (deg w+t)
    linear_combination
      -(sgn k (t*a) * sgn k (t*(p+r)) * f (atom w) * mu k (a+(p+r)) (deg w+t)) * h₁
      - (sgn k (t*a) * sgn k (t*(p+r)) * f (atom w) * mu k p r) * h₂

theorem mu_swap (a p r : ℤ) :
    sgn k (a*p) * mu k a r * mu k p (a+r) = mu k a p * mu k (a+p) r := by
  by_cases ha : a%2=0 <;> by_cases hp : p%2=0 <;> by_cases hr : r%2=0 <;>
    simp [mu,gradedMul,sgn,mul_even,ha,hp,hr,sum_parity]

theorem eval_sides (t : ℤ) (f : Functional k) (a : ℤ) (v : Outer k) :
    applyOuter t f (ort a v) = applyOuter t f (ol a v) := by
  induction v using induction_outer with
  | zero => simp
  | add _ _ h h' => simp only [map_add,h,h']
  | smul c _ h => simp only [map_smul,h]
  | base p w r =>
    rw [ort_elem,ol_elem,map_smul,map_smul,map_smul,smul_eq_mul,smul_eq_mul,smul_eq_mul,
      eval_elem,eval_elem,show p+(a+r)=a+p+r by omega]
    linear_combination
       (sgn k (t*(a+p+r)) * mu k (a+p+r) (deg w+t) * f (atom w)) * mu_swap (k := k) a p r

theorem eval_right (t : ℤ) (f : Functional k) (a : ℤ) {i : ℤ} {v : Outer k} (hv : Gr outerDeg i v) :
    applyOuter t f (ort a v) = sgn k (t*a) * mu k a (i+t) * applyOuter t f v := by
  rw [eval_sides,eval_left _ _ _ hv]

#print axioms eval_left
#print axioms eval_right
#print axioms normalized_barD
end HigherReconstruction.AbsoluteFixture.Shuffle.Reverse
