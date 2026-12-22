import HigherReconstruction.XZBarRecursion

/-!
# Bimodule homotopy of the identity to the shuffle projection

In contrast to H, fill is signed linear on *both* sides. The
positive-arity filler can be used because the residual at each
free word is a cycle, by the induction hypothesis on arity.
-/

noncomputable section
namespace HigherReconstruction.AbsoluteFixture.Shuffle.Reverse
open Finsupp XZ
universe u
variable {k : Type u} [Field k]

def comm : Outer k →ₗ[k] Outer k := barDiff.comp fill + fill.comp barDiff
theorem comm_apply (v : Outer k) : comm v = barDiff (fill v) + fill (barDiff v) := rfl

theorem comm_left (a : ℤ) (v : Outer k) : comm (ol a v) = ol a (comm v) := by
  rw [comm_apply,comm_apply,fill_left,ol_diff,map_smul,ol_diff,map_smul,fill_left,
    sgn_twice,sgn_twice,map_add]

theorem comm_right (a : ℤ) (v : Outer k) : comm (ort a v) = ort a (comm v) := by
  rw [comm_apply,comm_apply,fill_right,ort_diff,map_smul,ort_diff,map_smul,fill_right,
    sgn_twice,sgn_twice,map_add]

theorem comm_zero (v : Outer k) (h : Clean 0 v) : comm v = K v := by
  induction h with
  | zero => simp
  | add _ _ h h' => simp only [map_add,h,h']
  | smul c _ h => simp only [map_smul,h]
  | basis p w r _ hw =>
    have hz : w=[] := List.length_eq_zero_iff.mp hw
    subst w
    rw [generated,comm_left,comm_right,K_left,K_right,comm_apply,fill_step _ (by simp)]
    simp

theorem comm_step (n : ℕ) (ih : ∀ {v : Outer k}, Clean n v → comm v = K v)
    (w : List ℤ) (hw : 0 ∉ w) (hl : w.length = n+1) :
    comm (unitCell (k := k) w) = K (unitCell w) := by
  have hv : Clean (n+1) (unitCell (k := k) w) := .basis _ _ _ hw hl
  have hd : Clean n (barDiff (unitCell (k := k) w)) := clean_diff hv
  have he := ih hd
  rw [comm_apply,diff_sq hv,map_zero,add_zero,K_chain] at he
  have hz : barDiff (K (unitCell (k := k) w)-fill (barDiff (unitCell w)))=0 := by
    rw [map_sub,he,sub_self]
  have hc := (clean_K hv).sub (clean_fill hd)
  rw [comm_apply,fill_step w hw,positive_filling (Nat.succ_pos n) hc hz,sub_add_cancel]

theorem comm_eq {n : ℕ} {v : Outer k} (hv : Clean n v) : comm v = K v := by
  induction n generalizing v with
  | zero => exact comm_zero _ hv
  | succ n ih =>
    induction hv with
    | zero => simp
    | add _ _ h h' => simp only [map_add,h,h']
    | smul c _ h => simp only [map_smul,h]
    | basis p w r hw hl =>
      rw [generated,comm_left,comm_right,K_left,K_right,comm_step n ih w hw hl]

theorem homotopy {n : ℕ} {i : ℤ} {v : Outer k} (hv : Clean n v) (hg : Gr outerDeg i v) :
    barDiff (fill v) + fill (barDiff v) = v - J i (outerRev v) := by
  rw [← comm_apply,comm_eq hv,K_apply,proj_gr hg]

theorem kernel_filling {n : ℕ} {i : ℤ} {v : Outer k}
    (hv : Clean n v) (hg : Gr outerDeg i v) (hπ : outerRev v = 0) (hd : barDiff v = 0) :
    ∃ u, Clean (n+1) u ∧ Gr outerDeg (i-1) u ∧ outerRev u = 0 ∧ barDiff u = v := by
  have h := homotopy hv hg
  rw [hπ,map_zero,sub_zero,hd,map_zero,add_zero] at h
  refine ⟨K (fill v),clean_K (clean_fill hv),gr_K (gr_fill hg),reverse_K _,?_⟩
  rw [← K_chain,h,K_apply,proj_gr hg,hπ,map_zero,sub_zero]

#print axioms homotopy
#print axioms kernel_filling
end HigherReconstruction.AbsoluteFixture.Shuffle.Reverse
