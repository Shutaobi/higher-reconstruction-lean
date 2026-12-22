import HigherReconstruction.DiagonalAngularRealTwoAerialOneGroundACDRows
import HigherReconstruction.DiagonalAngularRealTwoAerialOneGroundBCDRows

noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.RealTwoAerial.OneGround

private theorem positive_of_pair_ne_zero (u v : ℝ) (h : u ≠ 0 ∨ v ≠ 0) :
    0 < u^2 + v^2 := by
  rcases h with hu | hv
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hu) (sq_nonneg _)
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hv)

/-- Collision and height hypotheses come from the literal open chart. -/
theorem actual_denominators_positive (q : OpenChart ℝ 1 1) :
    0 < radMinus (q.val (slots 0)) (q.val (slots 1)) ∧
    0 < radPlus (q.val (slots 0)) (q.val (slots 1)) ∧
    0 < groundRadius (q.val (slots 0)) (q.val (slots 1)) (q.val (slots 2)) := by
  let x := q.val (slots 0)
  let y := q.val (slots 1)
  let t := q.val (slots 2)
  have hy : 0 < y := q.property.1 1
  have hn : (x,y) ≠ ((0,1) : ℝ × ℝ) := by
    intro h
    have he : aerial q.val (1 : Fin 2) = aerial q.val 0 := h
    exact (by decide : (1 : Fin 2) ≠ 0) (q.property.2.1 he)
  change 0 < x^2 + (y-1)^2 ∧ 0 < x^2 + (y+1)^2 ∧
    0 < (t-x)^2 + y^2
  refine ⟨positive_of_pair_ne_zero _ _ ?_,
    positive_of_pair_ne_zero _ _ (Or.inr (add_pos hy zero_lt_one).ne'),
    positive_of_pair_ne_zero _ _ (Or.inr hy.ne')⟩
  by_cases hx : x = 0
  · exact Or.inr (fun h => hn (Prod.ext hx (sub_eq_zero.mp h)))
  · exact Or.inl hx

theorem actual_acd_det (q : Chart ℝ 1 1) :
    ((actualGraph false).rows q).det =
      let x := q (slots 0)
      let y := q (slots 1)
      let t := q (slots 2)
      centerGround t * (2 * ((t-x)*ax x y - y*ay x y) / groundRadius x y t) := by
  rw [← Matrix.det_submatrix_equiv_self slots, actual_acd_rows, mixed_det_explicit]

theorem actual_bcd_det (q : Chart ℝ 1 1) :
    ((actualGraph true).rows q).det =
      let x := q (slots 0)
      let y := q (slots 1)
      let t := q (slots 2)
      centerGround t * (2 * (t*bx x y - ay x y) / groundRadius x y t) := by
  rw [← Matrix.det_submatrix_equiv_self slots, actual_bcd_rows, mixed_det_explicit,
    mixed_bcd_numerator]

#print axioms actual_denominators_positive
#print axioms actual_acd_det
#print axioms actual_bcd_det
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.RealTwoAerial.OneGround
end
