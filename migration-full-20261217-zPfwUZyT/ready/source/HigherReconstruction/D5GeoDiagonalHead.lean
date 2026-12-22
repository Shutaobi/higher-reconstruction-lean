import HigherReconstruction.D5GeoVertexHead

/-! # Scalar vertex lifts commute with the diagonal moment -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry

namespace Moment
open CompletedQuotient
open CompletedGinzburg (finish finish_append composable_append)
open CompletedPathProduct (coeffs sumCuts sumCuts_only_first sumCuts_only_last)

namespace Disk
open GenericDoubleRoot Singular
variable {K : Type*} [Field K]

def points (K : Type*) [Field K] : (V → K) →+* P K where
  toFun := liftPoints
  map_one' := by
    apply ext
    intro v s
    rw [coeff_points,coeff_one]
    cases s <;> simp
  map_mul' f g := by
    apply ext
    intro v s
    rw [left_points,coeff_points,coeff_points]
    split <;> simp
  map_zero' := by
    apply ext
    intro v s
    rw [coeff_points,map_zero]
    simp
  map_add' f g := by
    apply ext
    intro v s
    rw [map_add,coeff_points,coeff_points,coeff_points]
    split <;> simp

theorem points_arrow (f : V → K) (a : Edge) :
    points K f * arrow a = PowerSeries.C (f (src a)) • arrow a := by
  change liftPoints f * _ = _
  simp [liftPoints,Finset.sum_mul,left_arrow,smul_ite]

theorem arrow_points (f : V → K) (a : Edge) :
    arrow a * points K f = PowerSeries.C (f (src (rev a))) • arrow a := by
  change _ * liftPoints f = _
  simp [liftPoints,Finset.mul_sum,right_arrow,smul_ite]

theorem point_loop (f : V → K) (a : Edge) :
    Commute (points K f) (arrow a * arrow (rev a)) := by
  change points K f * (arrow a * arrow (rev a)) = arrow a * arrow (rev a) * points K f
  rw [← mul_assoc,points_arrow,mul_assoc (arrow a),arrow_points,rev_rev,smul_mul_assoc,mul_smul_comm]

theorem point_term (f : V → K) (a : Edge) :
    Commute (points K f) (term a) := by
  have g := point_loop f (rev a)
  rw [rev_rev] at g
  exact (point_loop f a).sub_right g

theorem point_diag (f : V → K) (a : Weyl.Vec (Base K)) :
    Commute (points K f) (diag a) := by
  change liftPoints f * diag a = diag a * liftPoints f
  apply ext
  intro v w
  rw [left_points,right_points]
  cases w with
  | nil => rfl
  | cons => simp [diag,coeff_e]

theorem point_defect (f : V → K) (a : Weyl.Vec (Base K)) :
    Commute (points K f) (defect a) :=
  ((((point_term f Edge.u₁).add_right (point_term f Edge.u₂)).add_right
    (point_term f Edge.plus)).add_right (point_term f Edge.minus)).sub_right (point_diag f _)

theorem arrows_high (a : Edge) : (arrow a : P K) ∈ F K 1 := by
  intro v s
  cases s with
  | nil => simp [coeff_arrow]
  | cons => simp [Ideal.one_eq_top]

theorem term_high (a : Edge) : (term a : P K) ∈ F K 2 := by
  have h (u v : Edge) : (arrow u : P K)*arrow v ∈ F K 2 :=
    level_mul (ideal K) 1 1 (Ideal.mul_mem_mul (arrows_high u) (arrows_high v))
  exact (F K 2).sub_mem (h _ _) (h _ _)

theorem defect_high (a : Weyl.Vec (Base K)) (low : ∀ i, a i ∈ ideal K ^ 2) :
    defect a ∈ F K 2 := by
  have h : (μ : P K) ∈ F K 2 :=
    (F K 2).add_mem ((F K 2).add_mem ((F K 2).add_mem
      (term_high _) (term_high _)) (term_high _)) (term_high _)
  have hd (i : V) : Weyl.momentE a i ∈ ideal K ^ 2 := by
    fin_cases i <;> first | exact (ideal K ^ 2).sub_mem (low _) (low _) | exact (ideal K ^ 2).add_mem (low _) (low _)
  apply (F K 2).sub_mem h
  have hx (i : V) : Weyl.momentE a i • e i ∈ F K 2 := by
    intro v s
    rw [map_smul,smul_eq_mul]
    exact Ideal.mul_mem_right _ _ (Ideal.pow_le_pow_right (Nat.sub_le _ _) (hd i))
  exact (F K 2).add_mem ((F K 2).add_mem ((F K 2).add_mem
    ((F K 2).add_mem (hx 0) (hx 1)) (hx 2)) (hx 3)) (hx 4)


end Disk

end Moment

end HigherReconstruction.D5Contact.Formal.Geometry
