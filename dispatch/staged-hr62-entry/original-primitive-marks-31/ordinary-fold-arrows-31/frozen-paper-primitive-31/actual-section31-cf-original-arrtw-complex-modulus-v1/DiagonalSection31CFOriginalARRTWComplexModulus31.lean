import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Ring

/-! Euclidean complex modulus in the original real pair coordinates.
This is the modulus in ARRTW §3.2 Eq. (6), not the default product
norm on the chart coordinate type `ℝ × ℝ`. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

def cf31ARRTWComplexModulus31 (z : ℝ × ℝ) : ℝ := Real.sqrt (z.1 ^ 2 + z.2 ^ 2)

theorem cf31ARRTWComplexModulus_pos31 (z : ℝ × ℝ) (hz : z ≠ 0) :
    0 < cf31ARRTWComplexModulus31 z := by
  apply Real.sqrt_pos.mpr
  by_cases h : z.1 = 0
  · have h' : z.2 ≠ 0 := fun e => hz (Prod.ext h e)
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h')
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg _)

theorem cf31ARRTWComplexModulus_continuous31 : Continuous cf31ARRTWComplexModulus31 :=
  Real.continuous_sqrt.comp ((continuous_fst.pow 2).add (continuous_snd.pow 2))

theorem cf31ARRTWComplexModulus_smul_nonneg31 (c : ℝ) (hc : 0 ≤ c) (z : ℝ × ℝ) :
    cf31ARRTWComplexModulus31 (c • z) = c * cf31ARRTWComplexModulus31 z := by
  unfold cf31ARRTWComplexModulus31
  change Real.sqrt ((c*z.1)^2+(c*z.2)^2) = c * Real.sqrt (z.1^2+z.2^2)
  have e : (c*z.1)^2+(c*z.2)^2 = c^2*(z.1^2+z.2^2) := by ring
  rw [e,Real.sqrt_mul (sq_nonneg c),Real.sqrt_sq hc]

#print axioms cf31ARRTWComplexModulus_pos31
#print axioms cf31ARRTWComplexModulus_continuous31
#print axioms cf31ARRTWComplexModulus_smul_nonneg31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
