import HigherReconstruction.DiagonalSection31CFOriginalEyeCayleyCorner31

/-! The rectangular corner chart and the inward sector of the real
oriented blowup at the *same* Cayley point 1.  Both signs of the two-real
order will use this chart, but they are not identified.  This is a local
coordinate inverse, not an installation of the compactification. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle

def cf31EyeCornerBlowCoordinates (s t : ℝ) : ℝ × ℝ :=
  let v := s+t
  (v, 2*s/Real.sqrt (1+v*v))

def cf31EyeCornerBlowRestore (v ρ : ℝ) : ℝ × ℝ :=
  let s := (ρ/2)*Real.sqrt (1+v*v)
  (s, v-s)

private theorem cf31EyeCorner_axisRoot_pos (v : ℝ) :
    0 < Real.sqrt (1+v*v) :=
  Real.sqrt_pos.2 (add_pos_of_pos_of_nonneg zero_lt_one (mul_self_nonneg v))

theorem cf31EyeCornerBlow_leftInverse (s t : ℝ) :
    cf31EyeCornerBlowRestore (cf31EyeCornerBlowCoordinates s t).1
      (cf31EyeCornerBlowCoordinates s t).2 = (s,t) := by
  let v := s+t
  let r := Real.sqrt (1+v*v)
  have hr : r ≠ 0 := (cf31EyeCorner_axisRoot_pos v).ne'
  have e : ((2*s/r)/2)*r = s := by
    field_simp [hr] <;> ring
  apply Prod.ext
  · exact e
  · change v-((2*s/r)/2)*r = t
    rw [e]
    dsimp [v]
    ring

theorem cf31EyeCornerBlow_rightInverse (v ρ : ℝ) :
    cf31EyeCornerBlowCoordinates (cf31EyeCornerBlowRestore v ρ).1
      (cf31EyeCornerBlowRestore v ρ).2 = (v,ρ) := by
  let r := Real.sqrt (1+v*v)
  let s := (ρ/2)*r
  have hr : r ≠ 0 := (cf31EyeCorner_axisRoot_pos v).ne'
  have e : s+(v-s) = v := by ring
  apply Prod.ext
  · exact e
  · change 2*s/Real.sqrt (1+(s+(v-s))*(s+(v-s))) = ρ
    rw [e]
    change 2*((ρ/2)*r)/r = ρ
    field_simp [hr] <;> ring

theorem cf31EyeCornerBlow_inward_iff (v ρ : ℝ) :
    (0 ≤ (cf31EyeCornerBlowRestore v ρ).1 ∧ 0 ≤ (cf31EyeCornerBlowRestore v ρ).2) ↔
      (0 ≤ ρ ∧ ρ ≤ 2*v/Real.sqrt (1+v*v)) := by
  let r := Real.sqrt (1+v*v)
  have hr : 0 < r := cf31EyeCorner_axisRoot_pos v
  change (0 ≤ (ρ/2)*r ∧ 0 ≤ v-(ρ/2)*r) ↔ (0 ≤ ρ ∧ ρ ≤ 2*v/r)
  constructor
  · rintro ⟨hs,ht⟩
    have hρ : 0 ≤ ρ := by
      have h : 0 ≤ ρ/2 := (mul_nonneg_iff_of_pos_right hr).mp hs
      linarith only [h]
    have h₂ := sub_nonneg.mp ht
    refine ⟨hρ,(le_div_iff₀ hr).2 ?_⟩
    nlinarith only [h₂]
  · rintro ⟨hρ,ht⟩
    refine ⟨mul_nonneg (div_nonneg hρ (by norm_num)) hr, sub_nonneg.mpr ?_⟩
    have h := (le_div_iff₀ hr).1 ht
    nlinarith only [h]

/-- The actual blowup direction after extracting the original radius
ρ from the translated Cayley formula. Its sign distinguishes the two
orders. -/
def cf31EyeCornerBlowDirection (ε v : ℝ) : ℝ × ℝ :=
  let r := Real.sqrt (1+v*v)
  (-v/r, -ε/r)

theorem cf31EyeCornerBlow_polar (ε s t : ℝ) :
    cf31EyeCornerTranslated ε s t =
      (cf31EyeCornerBlowCoordinates s t).2 •
        cf31EyeCornerBlowDirection ε (cf31EyeCornerBlowCoordinates s t).1 := by
  let v := s+t
  let r := Real.sqrt (1+v*v)
  have hr : r ≠ 0 := (cf31EyeCorner_axisRoot_pos v).ne'
  have hrr : r*r = 1+v*v := by
    simpa only [pow_two] using Real.sq_sqrt
      (show 0 ≤ 1+v*v from add_nonneg zero_le_one (mul_self_nonneg _))
  apply Prod.ext
  · change -(2*s*v)/(1+v*v) = (2*s/r)*(-v/r)
    rw [← hrr]
    field_simp [hr] <;> ring
  · change -(2*ε*s)/(1+v*v) = (2*s/r)*(-ε/r)
    rw [← hrr]
    field_simp [hr] <;> ring

theorem cf31EyeCornerBlow_direction_zero (ε : ℝ) :
    cf31EyeCornerBlowDirection ε 0 = (0,-ε) := by
  unfold cf31EyeCornerBlowDirection
  simp only [mul_zero,add_zero,Real.sqrt_one,neg_zero,zero_div,div_one]

theorem cf31EyeCornerBlow_endDirections :
    cf31EyeCornerBlowDirection 1 0 ≠ cf31EyeCornerBlowDirection (-1) 0 := by
  rw [cf31EyeCornerBlow_direction_zero,cf31EyeCornerBlow_direction_zero]
  intro h
  have h' : (-1:ℝ)= -(-1) := congrArg Prod.snd h
  norm_num at h'

#print axioms cf31EyeCornerBlow_leftInverse
#print axioms cf31EyeCornerBlow_rightInverse
#print axioms cf31EyeCornerBlow_inward_iff
#print axioms cf31EyeCornerBlow_polar
#print axioms cf31EyeCornerBlow_endDirections
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
end
