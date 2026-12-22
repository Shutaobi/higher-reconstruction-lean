import HigherReconstruction.XZBarOuter

/-!
# The bar extra degeneracy, before constructing bimodule homotopies

H is only signed right linear. Its left input is pushed onto the bar
word, except at the unit.  This is *not* yet a bimodule homotopy.
-/
noncomputable section
namespace HigherReconstruction.AbsoluteFixture.Shuffle.Reverse
open Finsupp XZ
universe u
variable {k : Type u} [Field k]

def unitCell (w : List ℤ) : Outer k := elem 0 w 0
def H : Outer k →ₗ[k] Outer k := linearCombination k fun x =>
  if x.1=0 then 0 else sgn k ((x.1-1)*x.2.2) • elem 0 (x.1::x.2.1) x.2.2

@[simp] theorem H_elem (p : ℤ) (w : List ℤ) (r : ℤ) :
    H (elem (k := k) p w r) =
      if p=0 then 0 else sgn k ((p-1)*r) • elem 0 (p::w) r := by simp [H,elem]
@[simp] theorem ol_cell (a : ℤ) (w : List ℤ) :
    ol a (unitCell (k := k) w) = elem a w 0 := by simp [unitCell]
@[simp] theorem ort_cell (a : ℤ) (w : List ℤ) :
    ort a (unitCell (k := k) w) = elem 0 w a := by simp [unitCell]
@[simp] theorem left_cell (a : ℤ) (w : List ℤ) :
    left a (atom (k := k) w) = elem a w 0 := Finsupp.mapDomain_single
@[simp] theorem right_cell (a : ℤ) (w : List ℤ) :
    right a (atom (k := k) w) = elem 0 w a := Finsupp.mapDomain_single
@[simp] theorem inner_cell (w : List ℤ) :
    inner (atom (k := k) w) = unitCell w := Finsupp.mapDomain_single
@[simp] theorem diff_cell (w : List ℤ) :
    barDiff (unitCell (k := k) w) = dBar (atom w) := by simp [unitCell]
@[simp] theorem H_cell (w : List ℤ) : H (unitCell (k := k) w) = 0 := by simp [unitCell]
@[simp] theorem H_sq (v : Outer k) : H (H v) = 0 := by
  induction v using induction_outer with
  | zero => simp
  | add _ _ h h' => simp [h,h']
  | smul r _ h => simp [h]
  | base p w r => by_cases hp : p=0 <;> simp [hp]

theorem minus_one (a : ℤ) : sgn k (a-1) = -sgn k a := by
  by_cases ha : a%2=0 <;> simp [sgn,prev,ha]

theorem H_rt_sign (p a r : ℤ) :
    sgn k (a*p) * sgn k ((p-1)*(a+r)) = sgn k a * sgn k ((p-1)*r) := by
  rw [mul_add,sgn_sum,← mul_assoc]
  congr 1
  by_cases hp : p%2=0 <;> by_cases ha : a%2=0 <;>
    simp [sgn,mul_even,prev,hp,ha]

theorem H_right (a : ℤ) (v : Outer k) :
    H (ort a v) = sgn k a • ort a (H v) := by
  induction v using induction_outer with
  | zero => simp
  | add _ _ h h' => simp only [map_add,h,h',smul_add]
  | smul r _ h => rw [map_smul,map_smul,map_smul,map_smul,h,smul_comm]
  | base p w r =>
    by_cases hp : p=0
    · simp [hp]
    · simp only [ort_elem,map_smul,H_elem,if_neg hp,mul_zero,zero_sgn,smul_smul]
      congr 1
      linear_combination mu k a r * H_rt_sign (k := k) p a r

theorem gr_H {i : ℤ} {v : Outer k} (hv : Gr outerDeg i v) :
    Gr outerDeg (i-1) (H v) := by
  induction hv with
  | zero => rw [map_zero]; exact .zero
  | add _ _ h h' => rw [map_add]; exact .add h h'
  | smul c _ h => rw [map_smul]; exact .smul c h
  | basis x h =>
    rcases x with ⟨p,w,r⟩
    change Gr _ _ (H (elem p w r))
    rw [H_elem];split
    · exact .zero
    · exact .smul _ (.basis _ (by simp [outerDeg,deg_head] at h ⊢; omega))

theorem H_inner (v : BW k) : H (inner v) = 0 := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add _ _ h h' => simp [h,h']
  | single w c =>
    rw [show single w c = c • atom w by simp [atom,smul_single]];simp

theorem H_pref (p : ℤ) (hp : p≠0) (v : BW k) :
    H (ol p (inner v)) = inner (pref p v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add _ _ h h' => simp [h,h']
  | single w c =>
    rw [show single w c = c • atom w by simp [atom,smul_single]]
    simp [hp,unitCell]

theorem H_merge (p a : ℤ) (w : List ℤ) :
    H (ol p (first (k := k) (a::w))) = inner (merge p a w) := by
  by_cases h : p+a=0 <;> simp [merge,first,mu,h,unitCell]

theorem H_last_sign (a p i : ℤ) :
    sgn k ((a-1)*(p-1+i)) =
      -sgn k p * sgn k ((a-1)*i) * sgn k ((p-1)*a) := by
  rw [mul_add,sgn_sum]
  have h : sgn k ((a-1)*(p-1)) = -sgn k p * sgn k ((p-1)*a) := by
    by_cases hp : p%2=0 <;> by_cases ha : a%2=0 <;>
      simp [sgn,mul_even,prev,hp,ha]
  rw [h];ring

theorem H_last (p : ℤ) (hp : p≠0) (w : List ℤ) (hw : w≠[]) :
    last (k := k) (p::w) = (-sgn k p) • H (ol p (last w)) := by
  induction w using List.reverseRecOn with
  | nil => contradiction
  | append_singleton v a =>
    rw [← List.cons_append,last_apply,last_apply,deg_head,H_last_sign]
    simp [hp,smul_smul,mul_assoc]

#print axioms H_right
#print axioms H_last
#print axioms gr_H
end HigherReconstruction.AbsoluteFixture.Shuffle.Reverse
