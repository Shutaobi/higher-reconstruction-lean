import HigherReconstruction.XZBarForwardGrade

/-!
# A strict bimodule retraction of the small complex
-/

noncomputable section
namespace HigherReconstruction.AbsoluteFixture.Shuffle.Reverse
open Finsupp XZ
universe u
variable {k : Type u} [Field k]

theorem reverse_comb {i : ℤ} {v : Outer k} (h : Gr outerDeg i v) (r q : ℤ) :
    outerRev (comb r q v) = transP q (actR (r-2*q) i (outerRev v)) := by
  rw [comb,reverse_left _ (gr_ort _ h),reverse_right _ h]
  simp [actL]

@[simp] theorem reverse_P (n : ℕ) : outerRev (columnP (k := k) n) = genP n := by
  rw [columnP,rev_inner,rev_p]
@[simp] theorem reverse_H (n : ℕ) : outerRev (columnH (k := k) n) = genH n := by
  rw [columnH,rev_inner,rev_h]

theorem reverse_Aop {i : ℤ} {v : Outer k} (h : Gr outerDeg i v) :
    outerRev (Aop v) = shiftA i (outerRev v) := by
  rw [Aop_apply,map_sub,reverse_left _ h,reverse_right _ h,actL_one]
  simp [actR]

@[simp] theorem trans_cell (n : ℕ) (q : ℤ) : transW q (cell (k := k) n) = mon n q := by
  simpa using trans_mon (k := k) q n 0

theorem back_LevP (r : ℤ) (x : W k) : outerRev (Lev r columnP x) = (x,0,0,0) := by
  induction x using induction_W with
  | zero => simp [Prod.ext_iff]
  | add _ _ h h' => simp [h,h']
  | smul _ _ h => simp [h]
  | base n q =>
    rw [Lev_mon,reverse_comb (gr_columnP _),reverse_P]
    unfold actR;split <;> simp [shiftE_apply,genP,transP_apply]

theorem back_LevH (r : ℤ) (x : W k) : outerRev (Lev r columnH x) = (0,0,x,0) := by
  induction x using induction_W with
  | zero => simp [Prod.ext_iff]
  | add _ _ h h' => simp [h,h']
  | smul _ _ h => simp [h]
  | base n q =>
    rw [Lev_mon,reverse_comb (gr_columnH _),reverse_H]
    unfold actR;split <;> simp [shiftE_apply,genH,transP_apply]

theorem back_LevAP (r : ℤ) (x : W k) : outerRev (Lev r AP x) = (0,x,0,0) := by
  induction x using induction_W with
  | zero => simp [Prod.ext_iff]
  | add _ _ h h' => simp [h,h']
  | smul _ _ h => simp [h]
  | base n q =>
    rw [Lev_mon,reverse_comb (gr_AP _),AP,reverse_Aop (gr_columnP _),reverse_P]
    unfold actR;split <;> simp [shiftE_apply,shiftA,shiftA₀_apply,genP,transP_apply]

theorem back_LevAH (r : ℤ) (x : W k) : outerRev (Lev r AH x) = (0,0,0,x) := by
  induction x using induction_W with
  | zero => simp [Prod.ext_iff]
  | add _ _ h h' => simp [h,h']
  | smul _ _ h => simp [h]
  | base n q =>
    rw [Lev_mon,reverse_comb (gr_AH _),AH,reverse_Aop (gr_columnH _),reverse_H]
    unfold actR;split <;> simp [shiftE_apply,shiftA,shiftA₀_apply,genH,transP_apply]

theorem reverse_J (j : ℤ) (x : P k) : outerRev (J j x) = x := by
  simp [J_apply,back_LevP,back_LevAP,back_LevH,back_LevAH]

#print axioms reverse_J
end HigherReconstruction.AbsoluteFixture.Shuffle.Reverse
