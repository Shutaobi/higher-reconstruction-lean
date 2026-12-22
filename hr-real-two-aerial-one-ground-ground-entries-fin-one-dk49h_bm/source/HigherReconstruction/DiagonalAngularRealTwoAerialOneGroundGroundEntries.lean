import HigherReconstruction.DiagonalAngularRealTwoAerialOneGroundEdgeRead

noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.RealTwoAerial.OneGround

theorem slot_x : slots 0 = .inl (0,false) := rfl
theorem slot_y : slots 1 = .inl (0,true) := rfl
theorem slot_t : slots 2 = .inr 0 := rfl

/-- The two ground-target rows do not depend on the orientation of
the moving/anchor edge occupying the first numbered row. -/
theorem actual_c_row (q : Chart ℝ 1 1) (back : Bool) (u v : ℝ) (j : Fin 3) :
    ((actualGraph back).rows q).submatrix slots slots 1 j =
      mixedRows u v (q (slots 0)) (q (slots 1)) (q (slots 2)) 1 j := by
  rw [actual_row_entry]
  fin_cases j
  all_goals
    simp [rowSource, rowTarget, slot_x, slot_y, slot_t, form, point, aerial, tangent,
      speed, bar, dArg, radius, Pi.single_apply, mixedRows, centerGround, pow_two,
      sub_eq_add_neg, div_eq_mul_inv]
  all_goals ring_nf

private theorem finTwo_cases_one {α : Type} (x : α) (f : Fin 1 → α) :
    Fin.cases x f (1 : Fin 2) = f 0 := rfl

theorem actual_d_row (q : Chart ℝ 1 1) (back : Bool) (u v : ℝ) (j : Fin 3) :
    ((actualGraph back).rows q).submatrix slots slots 2 j =
      mixedRows u v (q (slots 0)) (q (slots 1)) (q (slots 2)) 2 j := by
  rw [actual_row_entry]
  fin_cases j
  all_goals
    simp [rowSource, rowTarget, slot_x, slot_y, slot_t, form, point, aerial, tangent,
      speed, finTwo_cases_one, bar, dArg, radius, Pi.single_apply, mixedRows, movableGround, groundRadius,
      pow_two, sub_eq_add_neg, div_eq_mul_inv]
  all_goals ring_nf

#print axioms actual_c_row
#print axioms actual_d_row
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.RealTwoAerial.OneGround
end
