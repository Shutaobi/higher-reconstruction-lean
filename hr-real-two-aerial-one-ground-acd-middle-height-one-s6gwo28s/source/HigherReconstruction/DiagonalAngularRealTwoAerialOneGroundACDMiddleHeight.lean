import HigherReconstruction.DiagonalAngularRealTwoAerialOneGroundACDLowHeight

noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.RealTwoAerial.OneGround

/-- If the height is at least 1/2, the moving ground-edge radius
is bounded below uniformly in the ground coordinate. -/
theorem half_le_ground_radius_sqrt (x y t : ℝ) (hy : 1/2 ≤ y) :
    (1/2 : ℝ) ≤ Real.sqrt (groundRadius x y t) := by
  have hr : y^2 ≤ groundRadius x y t := by
    unfold groundRadius
    linarith [sq_nonneg (t-x)]
  have hsq : (1/2 : ℝ)^2 ≤ y^2 :=
    (sq_le_sq₀ (by norm_num) (by linarith)).mpr hy
  have hn : 0 ≤ groundRadius x y t := (sq_nonneg _).trans hr
  apply (sq_le_sq₀ (by norm_num) (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt hn]
  exact hsq.trans hr

theorem actual_acd_middle_of_radius (q : OpenChart ℝ 1 1) (p : ℝ) (hp : 0 < p)
    (hy : 1/2 ≤ q.val (slots 1))
    (hprod : p^2 ≤ radMinus (q.val (slots 0)) (q.val (slots 1)) *
      radPlus (q.val (slots 0)) (q.val (slots 1))) :
    |((actualGraph false).rows q.val).det| ≤
      8 * centerGround (q.val (slots 2)) / p := by
  let x := q.val (slots 0)
  let y := q.val (slots 1)
  let t := q.val (slots 2)
  have hlow := half_le_ground_radius_sqrt x y t hy
  have hc : 0 ≤ centerGround t := by
    unfold centerGround
    exact div_nonneg (by norm_num) (by positivity)
  have hden : p/2 ≤ p * Real.sqrt (groundRadius x y t) := by
    calc
      p/2 = p*(1/2) := by ring
      _ ≤ p * Real.sqrt (groundRadius x y t) := mul_le_mul_of_nonneg_left hlow hp.le
  calc
    _ ≤ 4 * centerGround t / (p * Real.sqrt (groundRadius x y t)) :=
      actual_acd_abs_of_radius_bound q p hp hprod
    _ ≤ 4 * centerGround t / (p/2) :=
      div_le_div_of_nonneg_left (mul_nonneg (by norm_num) hc) (by positivity) hden
    _ = 8 * centerGround t / p := by
      field_simp [hp.ne']
      all_goals ring

/-- Use this radius bound on the bounded box around the collision. The
pointwise inequality itself is valid at every height at least 1/2. -/
theorem actual_acd_near_collision_bound (q : OpenChart ℝ 1 1)
    (hy : 1/2 ≤ q.val (slots 1)) :
    |((actualGraph false).rows q.val).det| ≤
      8 * centerGround (q.val (slots 2)) /
        Real.sqrt (radMinus (q.val (slots 0)) (q.val (slots 1))) := by
  let x := q.val (slots 0)
  let y := q.val (slots 1)
  have hm : 0 < radMinus x y := (actual_denominators_positive q).1
  have hypos : 0 < y := by linarith
  have hplus : 1 ≤ radPlus x y := by
    unfold radPlus
    nlinarith [sq_nonneg x, sq_nonneg y]
  apply actual_acd_middle_of_radius q (Real.sqrt (radMinus x y)) (Real.sqrt_pos.mpr hm) hy
  rw [Real.sq_sqrt hm.le]
  calc
    radMinus x y = radMinus x y * 1 := by ring
    _ ≤ radMinus x y * radPlus x y := mul_le_mul_of_nonneg_left hplus hm.le

/-- The complementary far-x bound on the middle-height strip, used at |x|>1. -/
theorem actual_acd_middle_far_x_bound (q : OpenChart ℝ 1 1)
    (hy : 1/2 ≤ q.val (slots 1)) (hx : q.val (slots 0) ≠ 0) :
    |((actualGraph false).rows q.val).det| ≤
      8 * centerGround (q.val (slots 2)) / (q.val (slots 0))^2 := by
  let x := q.val (slots 0)
  let y := q.val (slots 1)
  have hx2 : 0 < x^2 := sq_pos_of_ne_zero hx
  have hm : x^2 ≤ radMinus x y := by unfold radMinus; linarith [sq_nonneg (y-1)]
  have hp : x^2 ≤ radPlus x y := by unfold radPlus; linarith [sq_nonneg (y+1)]
  apply actual_acd_middle_of_radius q (x^2) hx2 hy
  rw [pow_two (x^2)]
  exact mul_le_mul hm hp hx2.le (hx2.le.trans hm)

#print axioms half_le_ground_radius_sqrt
#print axioms actual_acd_middle_of_radius
#print axioms actual_acd_near_collision_bound
#print axioms actual_acd_middle_far_x_bound
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.RealTwoAerial.OneGround
end
