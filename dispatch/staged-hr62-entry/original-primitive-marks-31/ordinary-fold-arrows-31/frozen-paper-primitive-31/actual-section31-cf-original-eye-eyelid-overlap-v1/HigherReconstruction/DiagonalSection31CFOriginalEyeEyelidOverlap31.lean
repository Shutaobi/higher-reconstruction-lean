import HigherReconstruction.DiagonalSection31CFOriginalEyeCayleyCorner31

/-! Both eyelids are restrictions of the same ordered pair. Switching
which aerial point is i applies the original positive-affine
normalization, and the Qε to upper overlap retains the same ε. The
displayed scalar orientation factors are read from the indicated
Jacobian entries, not from a different order on the two real points. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle

def cf31EyeSwapGauge (q : ℝ × ℝ) : ℝ × ℝ :=
  cfAffinePointNormalize31 q.1 q.2 ((0:ℝ),1)

theorem cf31EyeSwapGauge_coordinates (x y : ℝ) :
    cf31EyeSwapGauge (x,y) = (-x/y,1/y) := by
  apply Prod.ext
  · change ((0:ℝ)-x)/y = -x/y
    rw [zero_sub]
  · rfl

theorem cf31EyeSwapGauge_twice (x y : ℝ) (hy : y ≠ 0) :
    cf31EyeSwapGauge (cf31EyeSwapGauge (x,y)) = (x,y) := by
  rw [cf31EyeSwapGauge_coordinates,cf31EyeSwapGauge_coordinates]
  apply Prod.ext
  · change -(-x/y)/(1/y) = x
    field_simp [hy] <;> ring
  · change (1:ℝ)/(1/y) = y
    field_simp [hy] <;> ring

theorem cf31EyeCorner_toUpper_read (ε s t : ℝ) (hs : s ≠ 0) (ht : t ≠ 0) :
    cf31EyeSwapGauge (cf31EyeCornerGauge ε s t) =
      cfAffinePointNormalize31 ε t ((0:ℝ),s) := by
  change cf31EyeSwapGauge (ε/s,t/s) = _
  rw [cf31EyeSwapGauge_coordinates]
  apply Prod.ext
  · change -(ε/s)/(t/s) = (0-ε)/t
    rw [zero_sub]
    field_simp [hs,ht] <;> ring
  · change 1/(t/s) = s/t
    field_simp [hs,ht] <;> ring

theorem cf31EyeUpper_orientationFactor (h : ℝ) (hh : 0 < h) :
    (-1/h)*(-1/(h*h)) = 1/(h*h*h) ∧ 0 < 1/(h*h*h) := by
  refine ⟨?_,div_pos zero_lt_one (mul_pos (mul_pos hh hh) hh)⟩
  field_simp [hh.ne'] <;> ring

theorem cf31EyeCornerLower_orientationFactor (ε s : ℝ) (hs : 0 < s) :
    (-ε/(s*s))*(1/s) = -ε/(s*s*s) := by
  field_simp [hs.ne']

theorem cf31EyeCornerUpper_orientationFactor (ε t : ℝ) (ht : 0 < t) :
    -(ε/(t*t)*(1/t)) = -ε/(t*t*t) := by
  field_simp [ht.ne']

#print axioms cf31EyeSwapGauge_twice
#print axioms cf31EyeCorner_toUpper_read
#print axioms cf31EyeUpper_orientationFactor
#print axioms cf31EyeCornerLower_orientationFactor
#print axioms cf31EyeCornerUpper_orientationFactor
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
end
