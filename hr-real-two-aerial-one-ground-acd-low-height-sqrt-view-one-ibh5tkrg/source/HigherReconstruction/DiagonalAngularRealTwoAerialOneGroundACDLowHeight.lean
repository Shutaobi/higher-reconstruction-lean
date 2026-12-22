import HigherReconstruction.DiagonalAngularRealTwoAerialOneGroundACDHighMajorant
import Mathlib.Data.Real.Sqrt

noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.RealTwoAerial.OneGround

/-- An absolute determinant estimate with any positive lower radius
bound, on this exact chart and for the fixed acd graph. -/
theorem actual_acd_abs_of_radius_bound (q : OpenChart ℝ 1 1) (p : ℝ)
    (hp : 0 < p)
    (hprod : p^2 ≤ radMinus (q.val (slots 0)) (q.val (slots 1)) *
        radPlus (q.val (slots 0)) (q.val (slots 1))) :
    |((actualGraph false).rows q.val).det| ≤
      4 * centerGround (q.val (slots 2)) /
        (p * Real.sqrt (groundRadius (q.val (slots 0)) (q.val (slots 1)) (q.val (slots 2)))) := by
  let x := q.val (slots 0)
  let y := q.val (slots 1)
  let t := q.val (slots 2)
  let r := groundRadius x y t
  change p^2 ≤ radMinus x y * radPlus x y at hprod
  have hr : 0 < r := (actual_denominators_positive q).2.2
  have hs : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr
  have hcr : 0 ≤ centerGround t := by
    unfold centerGround
    exact div_nonneg (by norm_num) (by positivity)
  have hm : 0 ≤ 4 * centerGround t / (p * Real.sqrt r) :=
    div_nonneg (mul_nonneg (by norm_num) hcr) (mul_nonneg hp.le hs.le)
  have hquot : 16 / ((radMinus x y * radPlus x y)*r) ≤ 16/(p^2*r) :=
    div_le_div_of_nonneg_left (by norm_num) (mul_pos (sq_pos_of_ne_zero hp.ne') hr)
      (mul_le_mul_of_nonneg_right hprod hr.le)
  have hh := (actual_acd_det_sq_bound q).trans
    (mul_le_mul_of_nonneg_left hquot (sq_nonneg (centerGround t)))
  have he : (centerGround t)^2 * (16/(p^2*r)) =
      (4 * centerGround t / (p * Real.sqrt r))^2 := by
    rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hr.le]
    field_simp [hp.ne', hr.ne']
    all_goals ring
  rw [he] at hh
  apply (sq_le_sq₀ (abs_nonneg _) hm).mp
  simpa only [sq_abs] using hh

theorem low_height_radii (x y : ℝ) (hy : 0 < y) (hlo : y ≤ 1/2) :
    x^2+1/4 ≤ radMinus x y ∧ x^2+1/4 ≤ radPlus x y := by
  constructor
  · unfold radMinus
    have h : 0 ≤ (1/2-y)*(3/2-y) := mul_nonneg (by linarith) (by linarith)
    nlinarith
  · unfold radPlus
    nlinarith [sq_nonneg y]

/-- Low height, including the small-y moving Cauchy spike. This pointwise
statement does not integrate, discard null sets, or assume Fubini. -/
theorem actual_acd_low_height_bound (q : OpenChart ℝ 1 1) (hlo : q.val (slots 1) ≤ 1/2) :
    |((actualGraph false).rows q.val).det| ≤
      let x := q.val (slots 0)
      let y := q.val (slots 1)
      let t := q.val (slots 2)
      4 * centerGround t / ((x^2+1/4) * Real.sqrt (groundRadius x y t)) := by
  let x := q.val (slots 0)
  let y := q.val (slots 1)
  have hy : 0 < y := q.property.1 1
  have hp : 0 < x^2+1/4 := by positivity
  obtain ⟨hm,hr⟩ := low_height_radii x y hy hlo
  apply actual_acd_abs_of_radius_bound q (x^2+1/4) hp
  rw [pow_two]
  exact mul_le_mul hm hr hp.le (hp.le.trans hm)

#print axioms actual_acd_abs_of_radius_bound
#print axioms low_height_radii
#print axioms actual_acd_low_height_bound
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.RealTwoAerial.OneGround
end
