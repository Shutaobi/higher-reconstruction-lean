import HigherReconstruction.DiagonalSection31CFOriginalARRTWS1GraftInverse31
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Smoothness of the exact inverse parameter change, including at
radius zero. The normal multiplier is the same positive source-height
factor, and the restored ground tuple is increasing with the same
labels. No smooth structure on an auxiliary closure is asserted. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

private theorem cf31ARRTWS1Inverse_fst31 :
    ContDiff ℝ 1 (fun t : CF31ARRTWS1GraftFrame31 => t.1) :=
  contDiff_fst

private theorem cf31ARRTWS1Inverse_tail31 :
    ContDiff ℝ 1 (fun t : CF31ARRTWS1GraftFrame31 => t.2.2) :=
  contDiff_snd.comp contDiff_snd

/-- These quantities are polynomial in the source frame and native
collar coordinates, apart from division by the fixed √2. -/
theorem cf31ARRTWS1Inverse_smooth31 :
    ContDiff ℝ 1 (fun t : CF31ARRTWS1GraftFrame31 => t.1.2 / Real.sqrt 2) ∧
      ContDiff ℝ 1 cf31ARRTWS1InverseCenter31 ∧
      ContDiff ℝ 1 cf31ARRTWS1InverseRadius31 ∧
      ContDiff ℝ 1 cf31ARRTWS1InverseShape31 := by
  have ha := cf31ARRTWS1Inverse_fst31
  have hu := cf31ARRTWS1Inverse_tail31
  have ht : ContDiff ℝ 1 (fun t : CF31ARRTWS1GraftFrame31 => t.2.1) :=
    contDiff_fst.comp contDiff_snd
  have h := ha.snd
  have f := h.div_const (Real.sqrt (2:ℝ))
  have h₀ := ha.fst.add (((h.mul ht).mul hu.fst).div_const 2)
  have h₁ := h.add (((h.mul ht).mul hu.snd).div_const 2)
  exact ⟨f,h₀.prodMk h₁,f.mul ht,
    (hu.fst.div_const _).prodMk (hu.snd.div_const _)⟩

theorem cf31ARRTWS1Inverse_restoreGround_order31 {n : ℕ}
    (a : ℝ × ℝ) (h : 0 < a.2) (g : Fin n → ℝ) (hg : StrictMono g) :
    StrictMono (fun j => a.1 + a.2 * g j) := by
  intro i j hij
  have he := mul_lt_mul_of_pos_left (hg hij) h
  exact (add_lt_add_iff_left a.1).2 he

#print axioms cf31ARRTWS1Inverse_smooth31
#print axioms cf31ARRTWS1Inverse_restoreGround_order31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
