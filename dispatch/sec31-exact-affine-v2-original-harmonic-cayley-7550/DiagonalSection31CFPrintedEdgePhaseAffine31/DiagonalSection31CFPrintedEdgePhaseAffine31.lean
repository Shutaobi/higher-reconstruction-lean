import HigherReconstruction.DiagonalSection31CFPrintedEdgeCirclePullback31
import HigherReconstruction.HRMarkedCFAffinePropagator31

/-! Pointwise phase, not just a comparison of its derivative: the two
representatives of the same forgotten ordered pair differ by positive scale.
The direct and reflected differences use exactly the printed formula. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle

theorem cf31UnitPhase_pos_smul (s : ℝ) (hs : 0 < s)
    (z : ℝ × ℝ) (_hz : 0 < radius z) :
    cf31UnitPhase (s • z) = cf31UnitPhase z := by
  have rad : radius (s • z) = (s*s)*radius z := by
    change (s*z.1)*(s*z.1)+(s*z.2)*(s*z.2) = (s*s)*(z.1*z.1+z.2*z.2)
    ring
  have sq : Real.sqrt (s*s) = s := by
    rw [← pow_two, Real.sqrt_sq_eq_abs, abs_of_pos hs]
  have root : Real.sqrt (radius (s • z)) = s*Real.sqrt (radius z) := by
    rw [rad, Real.sqrt_mul (mul_nonneg hs.le hs.le), sq]
  apply Prod.ext
  · change (s*z.1) / Real.sqrt (radius (s • z)) = z.1 / Real.sqrt (radius z)
    rw [root, mul_div_mul_left _ _ (ne_of_gt hs)]
  · change (s*z.2) / Real.sqrt (radius (s • z)) = z.2 / Real.sqrt (radius z)
    rw [root, mul_div_mul_left _ _ (ne_of_gt hs)]

theorem cf31PrintedEdgePhase_affinePair {b n : ℕ} (G : Graph b n)
    (x : OpenChart ℝ b n) (e : Slot b n) (a s : ℝ) (hs : 0 < s) :
    let p := aerial x.val (G.src e)
    let q := point x.val (G.dst e)
    cf31PhaseMul
        (cf31UnitPhase (cfAffinePoint31 a s p - cfAffinePoint31 a s q))
        (bar (cf31UnitPhase (bar (cfAffinePoint31 a s p) - cfAffinePoint31 a s q))) =
      cf31PrintedEdgePhase G x.val e := by
  dsimp only
  rw [cfAffinePoint_bar31, cfAffinePoint_difference31, cfAffinePoint_difference31,
    cf31UnitPhase_pos_smul s hs _ (printedCF_directRadius_pos31 G x e),
    cf31UnitPhase_pos_smul s hs _ (printedCF_reflectedRadius_pos31 G x e)]
  rfl

#print axioms cf31UnitPhase_pos_smul
#print axioms cf31PrintedEdgePhase_affinePair
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
end
