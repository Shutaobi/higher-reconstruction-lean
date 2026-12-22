import HigherReconstruction.DiagonalAngularRealTwoAerialActualRows

noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.RealTwoAerial.OneGround

def ax (x y : ℝ) : ℝ := (1-y) / radMinus x y + (1+y) / radPlus x y
def ay (x y : ℝ) : ℝ := x / radMinus x y - x / radPlus x y
def bx (x y : ℝ) : ℝ := (1-y) / radMinus x y - (1+y) / radPlus x y
def byy (x y : ℝ) : ℝ := x / radMinus x y + x / radPlus x y
def groundRadius (x y t : ℝ) : ℝ := (t-x)^2 + y^2
def centerGround (t : ℝ) : ℝ := 2/(1+t^2)
def movableGround (x y t : ℝ) : ℝ := 2*y / groundRadius x y t

/-- Original column order is horizontal, vertical, ground. The signs
here are before any later edge-number permutation. -/
def mixedRows (u v x y t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![u,v,0; 0,0,centerGround t;
     -movableGround x y t, - (2*(t-x) / groundRadius x y t), movableGround x y t]

theorem mixed_bcd_numerator (x y t : ℝ) :
    (t-x)*bx x y - y*byy x y = t*bx x y - ay x y := by
  simp only [bx, byy, ay, div_eq_mul_inv]
  ring

theorem acd_first_row_norm_sq (x y : ℝ)
    (hm : radMinus x y ≠ 0) (hp : radPlus x y ≠ 0) :
    (ax x y)^2 + (ay x y)^2 = 4 / (radMinus x y * radPlus x y) := by
  unfold ax ay
  field_simp [hm, hp]
  unfold radMinus radPlus <;> ring

theorem mixed_det_explicit (u v x y t : ℝ) :
    (mixedRows u v x y t).det =
      centerGround t * (2 * ((t-x)*u - y*v) / groundRadius x y t) := by
  rw [mixedRows, Matrix.det_fin_three]
  simp [movableGround, div_eq_mul_inv] <;> ring

private theorem ax_reflect (x y : ℝ) : ax (-x) y = ax x y := by
  simp only [ax, radMinus, radPlus, neg_sq]
private theorem ay_reflect (x y : ℝ) : ay (-x) y = -(ay x y) := by
  simp only [ay, radMinus, radPlus, neg_sq, neg_div, sub_neg_eq_add]
  ring
private theorem bx_reflect (x y : ℝ) : bx (-x) y = bx x y := by
  simp only [bx, radMinus, radPlus, neg_sq]
private theorem byy_reflect (x y : ℝ) : byy (-x) y = -(byy x y) := by
  simp only [byy, radMinus, radPlus, neg_sq, neg_div]
  ring

/-- Pure determinant parity, not a measure statement or an L¹ result. -/
theorem mixed_det_horizontal_reflection (u v x y t : ℝ) :
    (mixedRows u (-v) (-x) y (-t)).det = -(mixedRows u v x y t).det := by
  rw [mixed_det_explicit, mixed_det_explicit]
  have h : -t - -x = -(t-x) := by ring
  simp only [centerGround, groundRadius, h, neg_sq, div_eq_mul_inv]
  ring

theorem acd_sign (x y t : ℝ) :
    (mixedRows (ax (-x) y) (ay (-x) y) (-x) y (-t)).det =
      -(mixedRows (ax x y) (ay x y) x y t).det := by
  rw [ax_reflect, ay_reflect, mixed_det_horizontal_reflection]

theorem bcd_sign (x y t : ℝ) :
    (mixedRows (bx (-x) y) (byy (-x) y) (-x) y (-t)).det =
      -(mixedRows (bx x y) (byy x y) x y t).det := by
  rw [bx_reflect, byy_reflect, mixed_det_horizontal_reflection]

#print axioms mixed_bcd_numerator
#print axioms acd_first_row_norm_sq
#print axioms mixed_det_explicit
#print axioms acd_sign
#print axioms bcd_sign
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.RealTwoAerial.OneGround
end
