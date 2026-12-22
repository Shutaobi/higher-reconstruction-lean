import HigherReconstruction.DiagonalAngularRealTwoAerialOneGroundDeterminants

noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.RealTwoAerial.OneGround

theorem acd_numerator_sq_bound (x y t : ℝ) :
    ((t-x)*ax x y - y*ay x y)^2 ≤
      groundRadius x y t * ((ax x y)^2 + (ay x y)^2) := by
  unfold groundRadius
  nlinarith [sq_nonneg ((t-x)*ay x y + y*ax x y)]

/-- Squared pointwise majorant on the actual chart. Taking square roots gives
the intended separated determinant estimate without asserting any integral. -/
theorem actual_acd_det_sq_bound (q : OpenChart ℝ 1 1) :
    (((actualGraph false).rows q.val).det)^2 ≤
      let x := q.val (slots 0)
      let y := q.val (slots 1)
      let t := q.val (slots 2)
      (centerGround t)^2 * (16 / ((radMinus x y * radPlus x y) * groundRadius x y t)) := by
  let x := q.val (slots 0)
  let y := q.val (slots 1)
  let t := q.val (slots 2)
  have hpos := actual_denominators_positive q
  have hm : 0 < radMinus x y := hpos.1
  have hp : 0 < radPlus x y := hpos.2.1
  have ht : 0 < groundRadius x y t := hpos.2.2
  have hb := acd_numerator_sq_bound x y t
  rw [acd_first_row_norm_sq x y hm.ne' hp.ne'] at hb
  rw [actual_acd_det]
  change (centerGround t * (2 * ((t-x)*ax x y - y*ay x y) / groundRadius x y t))^2 ≤ _
  rw [mul_pow, div_pow, mul_pow]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  norm_num only [show (2 : ℝ)^2 = 4 by norm_num]
  calc
    (4 * ((t-x)*ax x y - y*ay x y)^2) / (groundRadius x y t)^2 ≤
        (4 * (groundRadius x y t * (4 / (radMinus x y * radPlus x y)))) /
          (groundRadius x y t)^2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hb (by norm_num)) (sq_nonneg _)
    _ = 16 / ((radMinus x y * radPlus x y) * groundRadius x y t) := by
      field_simp [hm.ne', hp.ne', ht.ne']
      all_goals ring

/-- Both shifted aerial radii control the unshifted quadratic radius in the
large-height region, without discarding any part of the actual chart. -/
theorem acd_high_y_radii (x y : ℝ) (hy : 2 ≤ y) :
    (x^2+y^2)/4 ≤ radMinus x y ∧ (x^2+y^2)/4 ≤ radPlus x y := by
  constructor
  · unfold radMinus
    have hh : 0 ≤ (y-2)*(3*y-2) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith [sq_nonneg x]
  · unfold radPlus
    nlinarith [sq_nonneg x, sq_nonneg y]

#print axioms acd_numerator_sq_bound
#print axioms actual_acd_det_sq_bound
#print axioms acd_high_y_radii
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.RealTwoAerial.OneGround
end
