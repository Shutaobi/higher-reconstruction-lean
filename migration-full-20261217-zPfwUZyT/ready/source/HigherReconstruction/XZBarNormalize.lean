import HigherReconstruction.XZBarStrong

/-!
# Removing units commutes with the normalized bar differential

The untensored word-space contains labels 0 for convenient finite
operations. This projection checks exactly what happens to all
degenerate words, not just to those in the two shuffle images.
-/
noncomputable section
namespace HigherReconstruction.AbsoluteFixture.Shuffle.Reverse
open Finsupp XZ
universe u
variable {k : Type u} [Field k]

def N : Outer k →ₗ[k] Outer k := linearCombination k (fun t =>
  if 0 ∈ t.2.1 then 0 else elem t.1 t.2.1 t.2.2)

theorem N_elem (a : ℤ) (w : List ℤ) (b : ℤ) :
    N (elem (k := k) a w b) = if 0 ∈ w then 0 else elem a w b := by simp [N,elem]
theorem N_cell (w : List ℤ) :
    N (unitCell (k := k) w) = if 0 ∈ w then 0 else unitCell w := N_elem _ _ _

theorem N_id {n : ℕ} {v : Outer k} (hv : Clean n v) : N v = v := by
  induction hv with
  | zero => simp
  | add _ _ hx hy => simp only [map_add,hx,hy]
  | smul _ _ hx => simp only [map_smul,hx]
  | basis p w r hn _ => rw [N_elem,if_neg hn]

theorem N_left (a : ℤ) (v : Outer k) : N (ol a v) = ol a (N v) := by
  induction v using induction_outer with
  | zero => simp
  | add _ _ hx hy => simp only [map_add,hx,hy]
  | smul _ _ hx => simp only [map_smul,hx]
  | base p w r => by_cases hw : 0∈w <;> simp [N_elem,hw]

theorem N_right (a : ℤ) (v : Outer k) : N (ort a v) = ort a (N v) := by
  induction v using induction_outer with
  | zero => simp
  | add _ _ hx hy => simp only [map_add,hx,hy]
  | smul _ _ hx => simp only [map_smul,hx]
  | base p w r => by_cases hw : 0∈w <;> simp [N_elem,hw]

theorem N_H (v : Outer k) : N (H v) = H (N v) := by
  induction v using induction_outer with
  | zero => simp
  | add _ _ hx hy => simp only [map_add,hx,hy]
  | smul _ _ hx => simp only [map_smul,hx]
  | base p w r =>
    by_cases hw : 0∈w <;> by_cases hp : p=0
    all_goals simp [N_elem,hw,hp,eq_comm]

theorem N_pref_unit (v : BW k) : N (inner (pref 0 v)) = 0 := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add _ _ hx hy => simp [hx,hy]
  | single w c =>
    rw [show single w c = c • atom w by simp [atom,smul_single]]
    simp [N_cell]

theorem N_last_unit (w : List ℤ) (hw : w≠[]) : N (last (k := k) (0::w)) = 0 := by
  induction w using List.reverseRecOn with
  | nil => contradiction
  | append_singleton w a =>
    rw [← List.cons_append,last_apply,right_cell,map_smul,N_elem]
    simp

theorem N_diff_unit (w : List ℤ) : N (dBar (atom (k := k) (0::w))) = 0 := by
  cases w with
  | nil => rw [dBar_one,sub_self,map_zero]
  | cons a w =>
    rw [dBar_apply,F_atom,R_atom,I_atom,map_add,map_sub,N_last_unit _ (List.cons_ne_nil _ _),
      first,left_cell,inside,map_smul,map_add,map_smul,map_add,N_pref_unit]
    by_cases ha : a=0 <;> simp [merge,N_elem,ha,gradedMul,sgn,unitCell]
    split <;> simp

theorem N_diff_dirty (w : List ℤ) (hw : 0∈w) : N (dBar (atom (k := k) w)) = 0 := by
  induction w with
  | nil => contradiction
  | cons p w ih =>
    by_cases hp : p=0
    · subst p; exact N_diff_unit _
    have hw' : 0∈w := (List.mem_cons.mp hw).resolve_left (Ne.symm hp)
    cases w with
    | nil => contradiction
    | cons a w =>
      have h := Cbar_pos_leader (k := k) p a hp w
      rw [Cbar_apply,show H (elem (k := k) p (a::w) 0) = unitCell (p::a::w)
          by simp [hp,unitCell],diff_cell,barDiff_elem,ort_zero,add_zero] at h
      have he := congrArg (N (k := k)) h
      rw [map_add,N_H,map_smul,N_left,ih hw',map_zero,smul_zero,map_zero,add_zero,
        N_elem,if_pos hw'] at he
      exact he

theorem N_chain (v : Outer k) : N (barDiff v) = barDiff (N v) := by
  induction v using induction_outer with
  | zero => simp
  | add _ _ hx hy => simp only [map_add,hx,hy]
  | smul _ _ hx => simp only [map_smul,hx]
  | base p w r =>
    by_cases hw : 0∈w
    · rw [N_elem,if_pos hw,map_zero,barDiff_elem,map_smul,N_left,N_right,N_diff_dirty _ hw]
      simp
    · have h : Clean w.length (elem (k := k) p w r) := .basis _ _ _ hw rfl
      rw [N_id (clean_diff h),N_id h]

#print axioms N_chain
#print axioms N_diff_dirty
end HigherReconstruction.AbsoluteFixture.Shuffle.Reverse
