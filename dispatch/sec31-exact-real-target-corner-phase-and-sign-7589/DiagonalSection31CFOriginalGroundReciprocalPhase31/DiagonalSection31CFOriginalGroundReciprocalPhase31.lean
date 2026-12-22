import HigherReconstruction.DiagonalSection31CFOriginalOrbitHarmonicPhase31

/-! The lower ground-target interval, in exactly the gauge with the aerial
source at i. Its phase is branch-free. The reciprocal endpoint coordinate
is computed in the same phase, not by replacing the eye propagator. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle

def cf31LowerGroundPhase (x : ℝ) : ℝ × ℝ :=
  ((x*x-1)/(1+x*x), -(2*x)/(1+x*x))

def cf31LowerGroundReciprocalPhase (t : ℝ) : ℝ × ℝ :=
  ((1-t*t)/(1+t*t), -(2*t)/(1+t*t))

theorem cf31GroundGauge_phase (x : ℝ) :
    cf31HarmonicPairPhase ((0:ℝ),1) (x,0) = cf31LowerGroundPhase x := by
  have hr : radius ((-x,1) : ℝ × ℝ) = 1+x*x := by
    change (-x)*(-x)+(1:ℝ)*1 = 1+x*x
    ring
  have hb : radius ((-x,-1) : ℝ × ℝ) = 1+x*x := by
    change (-x)*(-x)+(-1:ℝ)*(-1) = 1+x*x
    ring
  have hd : 0 < 1+x*x := add_pos_of_pos_of_nonneg zero_lt_one (mul_self_nonneg x)
  let r := Real.sqrt (1+x*x)
  have hne : r ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hd)
  have hsq : r ^ 2 = 1+x*x := Real.sq_sqrt hd.le
  have hmul : r*r = 1+x*x := by simpa only [pow_two] using hsq
  have he : cf31HarmonicPairPhase ((0:ℝ),1) (x,0) =
      cf31PhaseMul (cf31UnitPhase (-x,1)) (bar (cf31UnitPhase (-x,-1))) := by
    have a : ((0,1) : ℝ × ℝ)-(x,0) = (-x,1) := by
      apply Prod.ext
      · exact zero_sub x
      · exact sub_zero (1:ℝ)
    have b : bar ((0,1) : ℝ × ℝ)-(x,0) = (-x,-1) := by
      apply Prod.ext
      · exact zero_sub x
      · exact sub_zero (-1:ℝ)
    rw [cf31HarmonicPairPhase,a,b]
  rw [he]
  unfold cf31UnitPhase
  rw [hr,hb]
  apply Prod.ext
  · change (-x/r)*(-x/r) - (1/r)*(-(-1/r)) = (x*x-1)/(1+x*x)
    rw [← hmul]
    field_simp [hne] <;> ring
  · change (1/r)*(-x/r) + (-x/r)*(-(-1/r)) = -(2*x)/(1+x*x)
    rw [← hmul]
    field_simp [hne] <;> ring

theorem cf31LowerGroundReciprocal_read (t : ℝ) (ht : t ≠ 0) :
    cf31LowerGroundPhase t⁻¹ = cf31LowerGroundReciprocalPhase t := by
  have d : 1+t*t ≠ 0 := ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one (mul_self_nonneg t))
  have di : 1+(t⁻¹)*(t⁻¹) ≠ 0 :=
    ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one (mul_self_nonneg t⁻¹))
  apply Prod.ext
  · change ((t⁻¹)*(t⁻¹)-1)/(1+(t⁻¹)*(t⁻¹)) = (1-t*t)/(1+t*t)
    apply (div_eq_div_iff di d).2
    field_simp [ht] <;> ring
  · change -(2*t⁻¹)/(1+(t⁻¹)*(t⁻¹)) = -(2*t)/(1+t*t)
    apply (div_eq_div_iff di d).2
    field_simp [ht] <;> ring

theorem cf31LowerGroundReciprocal_at_zero :
    cf31LowerGroundReciprocalPhase 0 = (1,0) := by
  apply Prod.ext <;> norm_num [cf31LowerGroundReciprocalPhase]

#print axioms cf31GroundGauge_phase
#print axioms cf31LowerGroundReciprocal_read
#print axioms cf31LowerGroundReciprocal_at_zero
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
end
