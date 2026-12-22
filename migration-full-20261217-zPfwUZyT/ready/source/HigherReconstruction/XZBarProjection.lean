import HigherReconstruction.XZBarRetract

/-!
# The shuffle projector and its kernel on the actual bar bimodule

Indexing by the degree of each basis cell yields a single linear
operator on finite sums across arbitrary degrees.
-/
noncomputable section
namespace HigherReconstruction.AbsoluteFixture.Shuffle.Reverse
open Finsupp XZ
universe u
variable {k : Type u} [Field k]

def proj : Outer k →ₗ[k] Outer k := linearCombination k fun x =>
   J (outerDeg x) (outerRev (elem x.1 x.2.1 x.2.2))
def K : Outer k →ₗ[k] Outer k := LinearMap.id - proj
theorem K_apply (v : Outer k) : K v = v - proj v := rfl

theorem proj_elem (p : ℤ) (w : List ℤ) (r : ℤ) :
    proj (elem (k := k) p w r) = J (outerDeg (p,w,r)) (outerRev (elem p w r)) := by
  simp [proj,elem]

theorem proj_gr {v : Outer k} {i : ℤ} (hv : Gr outerDeg i v) :
    proj v = J i (outerRev v) := by
  induction hv with
  | zero => simp
  | add _ _ h h' => simp only [map_add,h,h']
  | smul _ _ h => simp only [map_smul,h]
  | basis x h =>
    rcases x with ⟨p,w,r⟩
    rw [← h];exact proj_elem _ _ _

theorem gr_K {v : Outer k} {i : ℤ} (hv : Gr outerDeg i v) :
    Gr outerDeg i (K v) := by rw [K_apply,proj_gr hv]; exact hv.sub (gr_J _ _)

theorem K_cell (w : List ℤ) :
    K (unitCell (k := k) w) = unitCell w - J (deg w) (back w) := by
  rw [K_apply,unitCell,proj_elem]
  simp [outerDeg,actL,actR]

theorem gr_elem (p : ℤ) (w : List ℤ) (r : ℤ) :
    Gr outerDeg (outerDeg (p,w,r)) (elem (k := k) p w r) := .basis _ rfl

theorem K_left (a : ℤ) (v : Outer k) : K (ol a v) = ol a (K v) := by
  induction v using induction_outer with
  | zero => simp
  | add _ _ h h' => simp only [map_add,h,h']
  | smul _ _ h => simp only [map_smul,h]
  | base p w r =>
    have hv := gr_elem (k := k) p w r
    rw [K_apply,K_apply,proj_gr (gr_ol _ hv),proj_gr hv,reverse_left _ hv,map_sub,J_left]
theorem K_right (a : ℤ) (v : Outer k) : K (ort a v) = ort a (K v) := by
  induction v using induction_outer with
  | zero => simp
  | add _ _ h h' => simp only [map_add,h,h']
  | smul _ _ h => simp only [map_smul,h]
  | base p w r =>
    have hv := gr_elem (k := k) p w r
    rw [K_apply,K_apply,proj_gr (gr_ort _ hv),proj_gr hv,reverse_right _ hv,map_sub,J_right]

theorem K_chain (v : Outer k) : K (barDiff v) = barDiff (K v) := by
  induction v using induction_outer with
  | zero => simp
  | add _ _ h h' => simp only [map_add,h,h']
  | smul _ _ h => simp only [map_smul,h]
  | base p w r =>
    have hv := gr_elem (k := k) p w r
    rw [K_apply,K_apply,proj_gr (gr_barDiff hv),proj_gr hv,map_sub,J_chain,
      reverse_bimodule_chain hv]

@[simp] theorem K_J (j : ℤ) (x : P k) : K (J j x) = 0 := by
  rw [K_apply,proj_gr (gr_J _ _),reverse_J,sub_self]
@[simp] theorem reverse_K (v : Outer k) : outerRev (K v) = 0 := by
  induction v using induction_outer with
  | zero => simp
  | add _ _ h h' => simp only [map_add,h,h',add_zero]
  | smul _ _ h => simp only [map_smul,h,smul_zero]
  | base p w r =>
    rw [K_apply,proj_elem,map_sub,reverse_J,sub_self]
@[simp] theorem K_K (v : Outer k) : K (K v) = K v := by
  induction v using induction_outer with
  | zero => simp
  | add _ _ h h' => simp only [map_add,h,h']
  | smul _ _ h => simp only [map_smul,h]
  | base p w r =>
    rw [K_apply (K _),proj_gr (gr_K (gr_elem _ _ _)),reverse_K,map_zero,sub_zero]

theorem generated (p : ℤ) (w : List ℤ) (r : ℤ) :
    elem (k := k) p w r = ol p (ort r (unitCell w)) := by simp

@[simp] theorem K_empty : K (unitCell (k := k) []) = 0 := by
  rw [K_cell,back,show deg []=0 by rfl,J_p,columnP,p,run_zero,inner_cell,sub_self]

theorem clean_K {n : ℕ} {v : Outer k} (hv : Clean n v) :
    Clean n (K v) := by
  induction hv with
  | zero => rw [map_zero]; exact .zero
  | add _ _ h h' => rw [map_add]; exact .add h h'
  | smul c _ h => rw [map_smul]; exact .smul c h
  | basis p w r hn hl =>
    rw [generated,K_left,K_right,K_cell,← hl]
    exact clean_ol _ (clean_ort _ ((Clean.basis _ _ _ hn rfl).sub (clean_J_back _ _)))

#print axioms K_chain
#print axioms K_K
#print axioms K_J
#print axioms clean_K
end HigherReconstruction.AbsoluteFixture.Shuffle.Reverse
