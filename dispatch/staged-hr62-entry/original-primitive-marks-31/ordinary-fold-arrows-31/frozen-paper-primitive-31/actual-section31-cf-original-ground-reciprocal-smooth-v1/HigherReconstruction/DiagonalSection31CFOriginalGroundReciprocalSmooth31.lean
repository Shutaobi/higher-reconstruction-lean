import HigherReconstruction.DiagonalSection31CFOriginalGroundReciprocalPhase31
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Smooth endpoint expressions for the same ground-target phase.  The
positive collar parameter t gives x=t⁻¹ and x=(-t)⁻¹ at the two distinct
ends of the open lower interval, with no identification of the endpoints. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle

theorem cf31LowerGroundReciprocal_contDiff (σ : ℝ) :
    ContDiff ℝ ⊤ (fun t : ℝ => cf31LowerGroundReciprocalPhase (σ*t)) := by
  have l : ContDiff ℝ ⊤ (fun t : ℝ => σ*t) := contDiff_const.mul contDiff_id
  have l₂ : ContDiff ℝ ⊤ (fun t : ℝ => (σ*t)*(σ*t)) := l.mul l
  have d : ContDiff ℝ ⊤ (fun t : ℝ => 1+(σ*t)*(σ*t)) := contDiff_const.add l₂
  have ne (t : ℝ) : 1+(σ*t)*(σ*t) ≠ 0 :=
    ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one (mul_self_nonneg (σ*t)))
  have a : ContDiff ℝ ⊤ (fun t : ℝ => 1-(σ*t)*(σ*t)) := contDiff_const.sub l₂
  have c : ContDiff ℝ ⊤ (fun t : ℝ => -(2*(σ*t))) := (contDiff_const.mul l).neg
  exact (a.div d ne).prodMk (c.div d ne)

theorem cf31LowerGround_positiveEnd (t : ℝ) (ht : 0 < t) :
    cf31HarmonicPairPhase ((0:ℝ),1) (t⁻¹,0) = cf31LowerGroundReciprocalPhase t := by
  rw [cf31GroundGauge_phase, cf31LowerGroundReciprocal_read t ht.ne']

theorem cf31LowerGround_negativeEnd (t : ℝ) (ht : 0 < t) :
    cf31HarmonicPairPhase ((0:ℝ),1) ((-t)⁻¹,0) = cf31LowerGroundReciprocalPhase (-t) := by
  rw [cf31GroundGauge_phase, cf31LowerGroundReciprocal_read (-t) (neg_ne_zero.mpr ht.ne')]

#print axioms cf31LowerGroundReciprocal_contDiff
#print axioms cf31LowerGround_positiveEnd
#print axioms cf31LowerGround_negativeEnd
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
end
