import HigherReconstruction.XZBarClean

/-!
# Contraction in positive arity

The positive arity contraction is signed right-linear, *not* left
linear.  It gives a filling operator that can subsequently be used
only on new free generators in a bimodule homotopy construction.
-/
noncomputable section
namespace HigherReconstruction.AbsoluteFixture.Shuffle.Reverse
open Finsupp XZ
universe u
variable {k : Type u} [Field k]

def Cbar : Outer k →ₗ[k] Outer k := barDiff.comp H + H.comp barDiff
theorem Cbar_apply (v : Outer k) : Cbar v = barDiff (H v) + H (barDiff v) := rfl

@[simp] theorem Cbar_right (a : ℤ) (v : Outer k) :
    Cbar (ort a v) = ort a (Cbar v) := by
  rw [Cbar_apply,Cbar_apply,H_right,ort_diff,map_smul,ort_diff,map_smul,H_right,
    sgn_twice,sgn_twice,map_add]

theorem H_last_zero (w : List ℤ) : H (last (k := k) w) = 0 := by
  induction w using List.reverseRecOn with
  | nil => exact map_zero H
  | append_singleton v a => simp [last_apply]

theorem Cbar_gen (a : ℤ) (ha : a≠0) (w : List ℤ) :
    Cbar (unitCell (k := k) (a::w)) = unitCell (a::w) := by
  rw [Cbar_apply,H_cell,map_zero,zero_add,diff_cell,dBar_apply,F_atom,R_atom,I_atom,
    map_add,map_sub,H_last_zero,H_inner,first,left_cell,H_elem]
  simp [ha,unitCell]

theorem Cbar_pos_leader (p a : ℤ) (hp : p≠0) (w : List ℤ) :
    Cbar (elem (k := k) p (a::w) 0) = elem p (a::w) 0 := by
  have hs : H (elem (k := k) p (a::w) 0) = unitCell (p::a::w) := by simp [unitCell,hp]
  rw [Cbar_apply,hs,diff_cell,dBar_apply,F_atom,R_atom,I_atom,first,left_cell,
    H_last p hp _ (List.cons_ne_nil _ _),inside,map_smul,map_add,minus_one,
    ← H_pref p hp,← H_merge,barDiff_elem,ort_zero,add_zero,dBar_apply,
    F_atom,R_atom,I_atom]
  simp only [map_smul,map_add,map_sub,smul_add,smul_sub,neg_smul]
  abel

theorem right_generated (p : ℤ) (w : List ℤ) (r : ℤ) :
    elem (k := k) p w r = sgn k (r*p) • ort r (elem p w 0) := by simp

theorem Cbar_pos (p a : ℤ) (ha : a≠0) (w : List ℤ) (r : ℤ) :
    Cbar (elem (k := k) p (a::w) r) = elem p (a::w) r := by
  rw [right_generated,map_smul,Cbar_right]
  by_cases hp : p=0
  · subst p; exact congrArg (fun x : Outer k => sgn k (r*0) • ort r x) (Cbar_gen a ha w)
  · rw [Cbar_pos_leader _ _ hp]

theorem Cbar_clean {n : ℕ} (hn : 0<n) {v : Outer k} (hv : Clean n v) :
    Cbar v = v := by
  induction hv with
  | zero => simp
  | add _ _ h h' => simp only [map_add,h,h']
  | smul c _ h => simp only [map_smul,h]
  | basis p w r hw hl =>
    cases w with
    | nil => simp at hl;omega
    | cons a w =>
      exact Cbar_pos p a (fun h => hw (List.mem_cons.mpr (.inl h.symm))) w r

theorem positive_filling {n : ℕ} (hn : 0<n) {v : Outer k} (hv : Clean n v)
    (hz : barDiff v = 0) : barDiff (H v) = v := by
  simpa [Cbar_apply,hz] using Cbar_clean hn hv

@[simp] theorem diff_empty (p r : ℤ) : barDiff (elem (k := k) p [] r) = 0 := by
  simp [barDiff_elem,dBar_apply,first,last,inside]

theorem dBar_one (a : ℤ) : dBar (atom (k := k) [a]) = elem a [] 0 - elem 0 [] a := by
  simp [dBar_apply,first,last,inside,deg]

@[simp] theorem dBar_zero : dBar (atom (k := k) []) = 0 := by simp [dBar_apply,first,last,inside]

theorem Cbar_empty (p : ℤ) : Cbar (elem (k := k) p [] 0) = elem p [] 0 - elem 0 [] p := by
  by_cases hp : p=0
  · simp [Cbar_apply,hp]
  · have h : H (elem (k := k) p [] 0) = unitCell [p] := by simp [hp,unitCell]
    simp [Cbar_apply,h,dBar_one]

theorem Cbar_empty_full (p r : ℤ) :
    Cbar (elem (k := k) p [] r) = elem p [] r - mu k p r • elem 0 [] (p+r) := by
  rw [right_generated p [] r,map_smul,Cbar_right,Cbar_empty,map_sub,smul_sub]
  congr 1
  simp only [ort_elem,mul_zero,zero_sgn,smul_smul,add_comm r p]
  by_cases hp : p%2=0 <;> by_cases hr : r%2=0 <;>
    simp [mu,gradedMul,sgn,mul_even,hp,hr]

theorem Cbar_diff_single (p a : ℤ) :
    Cbar (barDiff (elem (k := k) p [a] 0)) = barDiff (elem p [a] 0) := by
  rw [barDiff_elem,ort_zero,dBar_one,map_sub,ol_elem,ol_elem]
  rw [map_smul,map_sub,map_smul,map_smul,Cbar_empty_full,Cbar_empty_full]
  simp only [mu_zero,one_smul,add_zero,smul_sub]
  abel

#print axioms Cbar_clean
#print axioms positive_filling
#print axioms Cbar_diff_single
end HigherReconstruction.AbsoluteFixture.Shuffle.Reverse
