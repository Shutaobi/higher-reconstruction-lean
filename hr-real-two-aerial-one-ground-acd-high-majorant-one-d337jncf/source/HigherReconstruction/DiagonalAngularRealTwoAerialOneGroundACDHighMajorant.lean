import HigherReconstruction.DiagonalAngularRealTwoAerialOneGroundACDAnalyticBounds

noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.RealTwoAerial.OneGround

/-- Explicit tail majorant: 32 / ((1+t²) * y * (x²+y²)).
This is only a pointwise theorem on the actual high-height chart. -/
def acdHighMajorant (x y t : ℝ) : ℝ :=
  16 * centerGround t / ((x^2+y^2)*y)

theorem acd_high_majorant_nonneg (x y t : ℝ) (hy : 2 ≤ y) :
    0 ≤ acdHighMajorant x y t := by
  have hc : 0 ≤ centerGround t := by
    unfold centerGround
    exact div_nonneg (by norm_num) (by positivity)
  have yp : 0 < y := by linarith
  exact div_nonneg (mul_nonneg (by norm_num) hc)
    (mul_nonneg (add_nonneg (sq_nonneg x) (sq_nonneg y)) yp.le)

theorem actual_acd_high_majorant (q : OpenChart ℝ 1 1) (hy : 2 ≤ q.val (slots 1)) :
    |((actualGraph false).rows q.val).det| ≤
      acdHighMajorant (q.val (slots 0)) (q.val (slots 1)) (q.val (slots 2)) := by
  let x := q.val (slots 0)
  let y := q.val (slots 1)
  let t := q.val (slots 2)
  change 2 ≤ y at hy
  let r := x^2+y^2
  let d := ((r/4)*(r/4))*y^2
  have yp : 0 < y := by linarith
  have rp : 0 < r := add_pos_of_nonneg_of_pos (sq_nonneg x) (sq_pos_of_ne_zero yp.ne')
  have dp : 0 < d := by
    exact mul_pos (mul_pos (div_pos rp (by norm_num)) (div_pos rp (by norm_num)))
      (sq_pos_of_ne_zero yp.ne')
  obtain ⟨hm,hp⟩ := acd_high_y_radii x y hy
  have ht : y^2 ≤ groundRadius x y t := by
    unfold groundRadius
    linarith [sq_nonneg (t-x)]
  have hmul : d ≤ (radMinus x y*radPlus x y)*groundRadius x y t := by
    have hr : 0 ≤ r/4 := div_nonneg rp.le (by norm_num)
    exact mul_le_mul (mul_le_mul hm hp hr (hr.trans hm)) ht
      (sq_nonneg _) (mul_nonneg (hr.trans hm) (hr.trans hp))
  have hquot : 16 / ((radMinus x y*radPlus x y)*groundRadius x y t) ≤ 16/d :=
    div_le_div_of_nonneg_left (by norm_num) dp hmul
  have hsq : (centerGround t)^2 * (16/d) = (acdHighMajorant x y t)^2 := by
    change (centerGround t)^2 * (16 / (((r/4)*(r/4))*y^2)) =
      (16*centerGround t/(r*y))^2
    field_simp [rp.ne', yp.ne']
    all_goals ring
  have hbound := (actual_acd_det_sq_bound q).trans
    (mul_le_mul_of_nonneg_left hquot (sq_nonneg (centerGround t)))
  rw [hsq] at hbound
  apply (sq_le_sq₀ (abs_nonneg _) (acd_high_majorant_nonneg x y t hy)).mp
  simpa only [sq_abs] using hbound

#print axioms acd_high_majorant_nonneg
#print axioms actual_acd_high_majorant
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.RealTwoAerial.OneGround
end
