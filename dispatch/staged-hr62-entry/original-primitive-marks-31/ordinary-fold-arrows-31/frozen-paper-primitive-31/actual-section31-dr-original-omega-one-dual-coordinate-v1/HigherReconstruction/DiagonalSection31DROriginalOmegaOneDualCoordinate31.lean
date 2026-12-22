import HigherReconstruction.DiagonalSection31DROriginalOmegaOneCutOneForm31
import Mathlib.Algebra.TrivSqZeroExt

/-! Coordinate read from the actual Sullivan quotient: two barycentric
coordinates go to t and 1−t, their differentials to ε and −ε.
The target is the existing square-zero polynomial extension, not a
new MC interval object. -/
noncomputable section
namespace HigherReconstruction.HRForms.Line
variable {k : Type} [Field k]

abbrev DualLine31 (k : Type) [Field k] :=
  TrivSqZeroExt (Polynomial k) (Polynomial k)

def dualGenerators31 (k : Type) [Field k] (i : Fin 2) (isD : Bool) : DualLine31 k :=
  if isD then
    if i = 0 then TrivSqZeroExt.inr 1 else TrivSqZeroExt.inr (-1)
  else
    if i = 0 then TrivSqZeroExt.inl Polynomial.X else TrivSqZeroExt.inl (1 - Polynomial.X)

private theorem dualGenerators_admissible31 (k : Type) [Field k] :
    Admissible (dualGenerators31 k) where
  tt _ _ := mul_comm _ _
  td _ _ := mul_comm _ _
  dd i j := by
    fin_cases i <;> fin_cases j <;> simp [dualGenerators31, TrivSqZeroExt.inr_mul_inr]
  sumT := by
    have hx : (Polynomial.X : Polynomial k) + (1 - Polynomial.X) = 1 := by abel
    rw [Fin.sum_univ_two]
    change (TrivSqZeroExt.inl (Polynomial.X : Polynomial k) : DualLine31 k) +
      TrivSqZeroExt.inl (1 - Polynomial.X) = 1
    rw [← TrivSqZeroExt.inl_add, hx, TrivSqZeroExt.inl_one]
  sumD := by
    rw [Fin.sum_univ_two]
    change (TrivSqZeroExt.inr (1 : Polynomial k) : DualLine31 k) + TrivSqZeroExt.inr (-1) = 0
    rw [← TrivSqZeroExt.inr_add, add_neg_cancel, TrivSqZeroExt.inr_zero]

def dualRead31 (k : Type) [Field k] : Forms k 1 →ₐ[k] DualLine31 k :=
  descend (dualGenerators31 k) (dualGenerators_admissible31 k)

theorem dualRead_time31 :
    dualRead31 k (time31 k) = TrivSqZeroExt.inl (Polynomial.X : Polynomial k) := by
  rw [time31, dualRead31, descend_x]
  simp only [dualGenerators31, Bool.false_eq_true, if_false, if_pos rfl]

theorem dualRead_dtime31 :
    dualRead31 k (dtime31 k) = TrivSqZeroExt.inr (1 : Polynomial k) := by
  rw [dtime31, dualRead31, descend_x]
  simp only [dualGenerators31, if_pos rfl]

#print axioms dualRead31
#print axioms dualRead_time31
#print axioms dualRead_dtime31
end HigherReconstruction.HRForms.Line
end
