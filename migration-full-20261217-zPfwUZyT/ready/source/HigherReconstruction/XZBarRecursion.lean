import HigherReconstruction.XZBarProjection

/-!
# Bimodule extension of the filling homotopy

At each *free* word use the right-linear extra degeneracy H to fill
the residual error. Extend these values to both outer factors with
the sign of degree −1. Since barDiff lowers arity by one, the trunk
at depth n is already the final answer on every word of arity n.
-/

noncomputable section
namespace HigherReconstruction.AbsoluteFixture.Shuffle.Reverse
open Finsupp XZ
universe u
variable {k : Type u} [Field k]

def extendOdd (X : List ℤ → Outer k) : Outer k →ₗ[k] Outer k :=
  linearCombination k (fun t => sgn k (t.1+t.2.2) • ol t.1 (ort t.2.2 (X t.2.1)))

theorem extendOdd_elem (X : List ℤ → Outer k) (p : ℤ) (w : List ℤ) (r : ℤ) :
    extendOdd X (elem p w r) = sgn k (p+r) • ol p (ort r (X w)) := by
  simp [extendOdd,elem]
theorem extendOdd_cell (X : List ℤ → Outer k) (w : List ℤ) :
    extendOdd X (unitCell w) = X w := by simp [unitCell,extendOdd_elem]

theorem extendOdd_left (X : List ℤ → Outer k) (a : ℤ) (v : Outer k) :
    extendOdd X (ol a v) = sgn k a • ol a (extendOdd X v) := by
  induction v using induction_outer with
  | zero => simp
  | add _ _ h h' => simp only [map_add,h,h',smul_add]
  | smul r _ h => rw [map_smul,map_smul,map_smul,map_smul,h,smul_comm]
  | base p w r =>
    simp only [ol_elem,extendOdd_elem,map_smul,ol_mul,sgn_sum,smul_smul]
    congr 1;ring

theorem extendOdd_right (X : List ℤ → Outer k) (a : ℤ) (v : Outer k) :
    extendOdd X (ort a v) = sgn k a • ort a (extendOdd X v) := by
  induction v using induction_outer with
  | zero => simp
  | add _ _ h h' => simp only [map_add,h,h',smul_add]
  | smul r _ h => rw [map_smul,map_smul,map_smul,map_smul,h,smul_comm]
  | base p w r =>
    simp only [ort_elem,extendOdd_elem,map_smul,ort_ol,ort_mul,sgn_sum,smul_smul]
    congr 1;ring

def stage : ℕ → Outer k →ₗ[k] Outer k
  | 0 => 0
  | n+1 => extendOdd (fun w => H (K (unitCell w) - stage n (barDiff (unitCell w))))

theorem stage_left (n : ℕ) (p : ℤ) (v : Outer k) :
    stage n (ol p v) = sgn k p • ol p (stage n v) := by
  cases n with
  | zero => simp [stage]
  | succ n => rw [stage]; exact extendOdd_left _ _ _

theorem stage_right (n : ℕ) (r : ℤ) (v : Outer k) :
    stage n (ort r v) = sgn k r • ort r (stage n v) := by
  cases n with
  | zero => simp [stage]
  | succ n => rw [stage]; exact extendOdd_right _ _ _

theorem gr_unit (w : List ℤ) : Gr outerDeg (deg w) (unitCell (k := k) w) :=
  .basis _ (by simp [outerDeg])

theorem gr_stage (n : ℕ) {i : ℤ} {v : Outer k} (hv : Gr outerDeg i v) :
    Gr outerDeg (i-1) (stage n v) := by
  induction n generalizing i v with
  | zero => rw [stage,LinearMap.zero_apply];exact .zero
  | succ n ih =>
    induction hv with
    | zero => rw [map_zero];exact .zero
    | add _ _ h h' => rw [map_add];exact .add h h'
    | smul c _ h => rw [map_smul]; exact .smul _ h
    | basis x h =>
      rcases x with ⟨p,w,r⟩
      change Gr _ _ (stage _ (elem p w r))
      rw [stage,extendOdd_elem]
      have he : i-1=deg w-1+r+p := by simp [outerDeg] at h;omega
      rw [he]
      have hw := gr_unit (k := k) w
      have h' := ih (gr_barDiff hw)
      rw [add_sub_cancel_right] at h'
      exact .smul _ (gr_ol _ (gr_ort _ (gr_H ((gr_K hw).sub h'))))

theorem clean_stage (n : ℕ) {v : Outer k} (hv : Clean n v) :
    Clean (n+1) (stage n v) := by
  induction n generalizing v with
  | zero => rw [stage,LinearMap.zero_apply];exact .zero
  | succ n ih =>
    induction hv with
    | zero => rw [map_zero];exact .zero
    | add _ _ h h' => rw [map_add];exact .add h h'
    | smul c _ h => rw [map_smul]; exact .smul _ h
    | basis p w r hw hl =>
      rw [stage,extendOdd_elem]
      have h : Clean (n+1) (unitCell (k := k) w) := .basis _ _ _ hw hl
      exact .smul _ (clean_ol _ (clean_ort _ (clean_H ((clean_K h).sub (ih (clean_diff h))))))

def fill : Outer k →ₗ[k] Outer k := linearCombination k
  (fun x => stage x.2.1.length (elem x.1 x.2.1 x.2.2))

theorem fill_elem (p : ℤ) (w : List ℤ) (r : ℤ) :
    fill (elem (k := k) p w r) = stage w.length (elem p w r) := by simp [fill,elem]

theorem fill_left (a : ℤ) (v : Outer k) : fill (ol a v) = sgn k a • ol a (fill v) := by
  induction v using induction_outer with
  | zero => simp
  | add _ _ h h' => simp only [map_add,h,h',smul_add]
  | smul r _ h => rw [map_smul,map_smul,map_smul,map_smul,h,smul_comm]
  | base p w r =>
    rw [fill_elem,← stage_left,ol_elem,map_smul,map_smul,fill_elem]

theorem fill_right (a : ℤ) (v : Outer k) : fill (ort a v) = sgn k a • ort a (fill v) := by
  induction v using induction_outer with
  | zero => simp
  | add _ _ h h' => simp only [map_add,h,h',smul_add]
  | smul r _ h => rw [map_smul,map_smul,map_smul,map_smul,h,smul_comm]
  | base p w r =>
    rw [fill_elem,← stage_right,ort_elem,map_smul,map_smul,map_smul,map_smul,fill_elem]

theorem fill_stage {n : ℕ} {v : Outer k} (hv : Clean n v) : fill v = stage n v := by
  induction hv with
  | zero => simp
  | add _ _ h h' => simp only [map_add,h,h']
  | smul _ _ h => simp only [map_smul,h]
  | basis p w r _ hl => rw [fill_elem,hl]

theorem clean_fill {n : ℕ} {v : Outer k} (hv : Clean n v) : Clean (n+1) (fill v) := by
  rw [fill_stage hv];exact clean_stage n hv

theorem gr_fill {i : ℤ} {v : Outer k} (hv : Gr outerDeg i v) :
    Gr outerDeg (i-1) (fill v) := by
  induction hv with
  | zero => rw [map_zero];exact .zero
  | add _ _ h h' => rw [map_add];exact .add h h'
  | smul c _ h => rw [map_smul];exact .smul c h
  | basis x h =>
    rcases x with ⟨p,w,r⟩
    change Gr _ _ (fill (elem p w r))
    rw [fill_elem];exact gr_stage _ (.basis _ h)

theorem fill_step (w : List ℤ) (hw : 0 ∉ w) :
    fill (unitCell (k := k) w) = H (K (unitCell w) - fill (barDiff (unitCell w))) := by
  cases w with
  | nil => simp [diff_cell,show fill (unitCell (k := k) []) = 0 by rw [unitCell,fill_elem];rfl]
  | cons a w =>
    have h : Clean (w.length+1) (unitCell (k := k) (a::w)) := .basis _ _ _ hw rfl
    rw [fill_stage h,stage,extendOdd_cell,fill_stage (clean_diff h)]
    rfl

#print axioms fill_step
#print axioms fill_left
#print axioms fill_right
#print axioms clean_fill
#print axioms gr_fill
end HigherReconstruction.AbsoluteFixture.Shuffle.Reverse
