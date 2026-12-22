import HigherReconstruction.DiagonalAngularRealTwoAerialOneGroundGroundEntries

noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.RealTwoAerial.OneGround

private theorem finTwo_cases_one {α : Type} (x : α) (f : Fin 1 → α) :
    Fin.cases x f (1 : Fin 2) = f 0 := rfl

theorem actual_a_row (q : Chart ℝ 1 1) (j : Fin 3) :
    ((actualGraph false).rows q).submatrix slots slots 0 j =
      mixedRows (ax (q (slots 0)) (q (slots 1))) (ay (q (slots 0)) (q (slots 1)))
        (q (slots 0)) (q (slots 1)) (q (slots 2)) 0 j := by
  rw [actual_row_entry]
  fin_cases j
  all_goals
    simp [rowSource, rowTarget, slot_x, slot_y, slot_t, form, point, aerial, tangent,
      speed, finTwo_cases_one, bar, dArg, radius, Pi.single_apply, mixedRows, ax, ay, radMinus,
      radPlus, pow_two, sub_eq_add_neg, div_eq_mul_inv]
  all_goals ring_nf

theorem actual_acd_rows (q : Chart ℝ 1 1) :
    ((actualGraph false).rows q).submatrix slots slots =
      mixedRows (ax (q (slots 0)) (q (slots 1))) (ay (q (slots 0)) (q (slots 1)))
        (q (slots 0)) (q (slots 1)) (q (slots 2)) := by
  ext i j
  fin_cases i
  · exact actual_a_row q j
  · exact actual_c_row q false _ _ j
  · exact actual_d_row q false _ _ j

#print axioms actual_a_row
#print axioms actual_acd_rows
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.RealTwoAerial.OneGround
end
