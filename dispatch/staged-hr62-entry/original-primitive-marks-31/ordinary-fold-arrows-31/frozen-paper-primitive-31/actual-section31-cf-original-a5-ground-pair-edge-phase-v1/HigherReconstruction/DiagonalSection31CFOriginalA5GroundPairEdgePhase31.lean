import HigherReconstruction.DiagonalSection31CFOriginalA5GroundPairCoordinates31
import HigherReconstruction.DiagonalSection31CFOriginalForgetReadsHarmonicPhase31

/-! On the two-ground-point S2 collar, both retained ground targets
really reduce to the same outer ground coordinate. This is the actual
harmonic angle on the original retained aerial source, with its
unreflected and reflected differences in the existing normalization.
Only the coordinate extension is provided here, not a choice of
compactification map at all corners. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

variable {b n : ℕ}

theorem cf31A5GroundPairAngleTargets_zero31
    (l : Fin n) (x : OpenChart ℝ b n) (p : Fin (b+1)) :
    cf31HarmonicPairPhase
      (aerial (cf31A5GroundPairExpand l x.val 0) p)
      ((cf31A5GroundPairExpand l x.val 0) (.inr l.castSucc), 0) =
        cf31HarmonicPairPhase (aerial x.val p) (x.val (.inr l), 0) ∧
    cf31HarmonicPairPhase
      (aerial (cf31A5GroundPairExpand l x.val 0) p)
      ((cf31A5GroundPairExpand l x.val 0) (.inr l.succ), 0) =
        cf31HarmonicPairPhase (aerial x.val p) (x.val (.inr l), 0) := by
  obtain ⟨hl, hr⟩ := cf31A5GroundPairExpand_read31 l x.val 0
  constructor
  · rw [cf31A5GroundPairExpand_aerial31, hl]
  · rw [cf31A5GroundPairExpand_aerial31, hr, add_zero]

end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end

#print axioms HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.cf31A5GroundPairAngleTargets_zero31
