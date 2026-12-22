import HigherReconstruction.DiagonalSection31CFOriginalEyeCayleyPhase31

/-! The actual two-real-point corner in both orders.  With p1=(0,s)
and p2=(ε,t), putting p1 at i gives (ε/s,t/s), not a new point of the
eye.  The translated Cayley coordinate retains the two signs ε. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle

def cf31EyeCornerGauge (ε s t : ℝ) : ℝ × ℝ := (ε/s,t/s)

def cf31EyeCornerTranslated (ε s t : ℝ) : ℝ × ℝ :=
  let v := s+t
  (-(2*s*v)/(1+v*v), -(2*ε*s)/(1+v*v))

private theorem cf31EyeCorner_denominator_scaled (ε s t : ℝ)
    (hε : ε*ε=1) (hs : s ≠ 0) :
    (ε/s)*(ε/s)+(1+t/s)*(1+t/s) = (1+(s+t)*(s+t))/(s*s) := by
  calc
    _ = (ε*ε+(s+t)*(s+t))/(s*s) := by
      field_simp [hs] <;> ring
    _ = _ := by rw [hε]

theorem cf31EyeCornerGauge_isOriginal (ε s t : ℝ) (hs : s ≠ 0) :
    cfAffinePointNormalize31 0 s (ε,t) = cf31EyeCornerGauge ε s t := by
  apply Prod.ext
  · change (ε-0)/s = ε/s
    rw [sub_zero]
  · rfl

theorem cf31EyeCornerCayley_read (ε s t : ℝ) (hε : ε*ε=1) (hs : s ≠ 0) :
    cf31EyeCayley (cf31EyeCornerGauge ε s t) - ((1:ℝ),0) =
      cf31EyeCornerTranslated ε s t := by
  let v := s+t
  let d := (ε/s)*(ε/s)+(1+t/s)*(1+t/s)
  have hv : 1+v*v ≠ 0 := (add_pos_of_pos_of_nonneg zero_lt_one (mul_self_nonneg v)).ne'
  have hscale : d = (1+v*v)/(s*s) := cf31EyeCorner_denominator_scaled ε s t hε hs
  have hd : d ≠ 0 := by
    rw [hscale]
    exact div_ne_zero hv (mul_ne_zero hs hs)
  apply Prod.ext
  · change (((ε/s)*(ε/s)+(t/s)*(t/s)-1)/d)-1 = -(2*s*v)/(1+v*v)
    have e : (ε/s)*(ε/s)+(t/s)*(t/s)-1 - d = -(2*v/s) := by
      dsimp [d,v]
      field_simp [hs] <;> ring
    calc
      _ = ((ε/s)*(ε/s)+(t/s)*(t/s)-1-d)/d := by
        field_simp [hd] <;> ring
      _ = -(2*s*v)/(1+v*v) := by
        rw [e,hscale]
        field_simp [hs,hv] <;> ring
  · change -(2*(ε/s))/d-0 = -(2*ε*s)/(1+v*v)
    rw [sub_zero,hscale]
    field_simp [hs,hv] <;> ring

theorem cf31EyeCornerTranslated_radius (ε s t : ℝ) (hε : ε*ε=1) :
    radius (cf31EyeCornerTranslated ε s t) = (2*s)*(2*s)/(1+(s+t)*(s+t)) := by
  let v := s+t
  let d := 1+v*v
  have hd : d ≠ 0 := (add_pos_of_pos_of_nonneg zero_lt_one (mul_self_nonneg v)).ne'
  change ((-(2*s*v))/d)*((-(2*s*v))/d) + ((-(2*ε*s))/d)*((-(2*ε*s))/d) =
    (2*s)*(2*s)/d
  have e : (-(2*s*v))*(-(2*s*v)) + (-(2*ε*s))*(-(2*ε*s)) = (2*s)*(2*s)*d := by
    calc
      _ = (2*s)*(2*s)*(v*v+ε*ε) := by ring
      _ = _ := by
        change (2*s)*(2*s)*(v*v+ε*ε) = (2*s)*(2*s)*(1+v*v)
        rw [hε,add_comm (v*v) 1]
  rw [div_mul_div_comm,div_mul_div_comm,← add_div,e]
  exact mul_div_mul_right _ _ hd

#print axioms cf31EyeCornerGauge_isOriginal
#print axioms cf31EyeCornerCayley_read
#print axioms cf31EyeCornerTranslated_radius
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
end
