import HigherReconstruction.D5GeoOrderedVertex

/-! # Exact evaluation of rightmost arrows and leading t's -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry

namespace Moment
open CompletedQuotient
open CompletedGinzburg (finish finish_append composable_append)
open CompletedPathProduct (coeffs sumCuts sumCuts_only_first sumCuts_only_last)

namespace Disk
open GenericDoubleRoot Singular
variable {K : Type*} [Field K]

namespace Ordered


theorem arrow_shift (p : P K) (j : Edge) : smaller (p * arrow j) = 0 := by
  have z : shiftDown (0:Base K) = 0 := by
    apply PowerSeries.ext;intro n;simp [shiftDown]
  apply ext
  intro v w
  simp [smaller,coeff_bundle,coeff_mul,sumCuts,coeff_arrow,z]

theorem smaller_τ (p : P K) : smaller (τ K * p) = scalarPart p := by
  simp [left_τ,smaller,scalarPart,down_up]

theorem rstrip_τ (p : P K) (j : Edge) :
    rstrip j (τ K * p) = τ K * rstrip j p := by
  rw [left_τ,left_τ,rstrip_smul]

namespace Change
variable (C : Change K)

theorem action_right_arrow (p : P K) (j : Edge) : C.action (p*arrow j) = C.action p * C.U j := by
  rw [C.unfold_action,head_zero ((L K 1).mul_mem_left p (arrows_high j)),arrow_shift,
    map_zero,mul_zero,zero_add,zero_add,Finset.sum_eq_single j]
  · rw [rstrip_arrow,if_pos rfl,C.action_right,mul_assoc,C.left]
  · intro i _ h;rw [rstrip_arrow,if_neg h,map_zero,zero_mul]
  · simp

theorem action_arrow (j : Edge) : C.action (arrow j) = C.U j := by
  simpa only [one_mul,C.action_one] using C.action_right_arrow 1 j

theorem action_scalar_left (p : P K) : C.action (τ K * p) = C.T * C.action p := by
  apply eq_of_jets
  intro n
  induction n generalizing p with
  | zero => exact anywhere _
  | succ n ih =>
    have e := congrArg C.action (suffix_split p)
    simp only [map_add,map_sum,action_right_arrow] at e
    rw [C.unfold_action (τ K*p),head_zero ((L K 1).mul_mem_right p τ_small),
      smaller_τ,zero_add,e,mul_add,Finset.mul_sum,add_sub_add_left_eq_sub,
      ← Finset.sum_sub_distrib]
    apply Submodule.sum_mem
    intro j _
    rw [rstrip_τ,← mul_assoc,← sub_mul]
    exact product (ih _) (C.U_small j)

theorem action_time : C.action (τ K) = C.T := by
  simpa only [mul_one,C.action_one] using C.action_scalar_left 1

theorem action_scalar_right (p : P K) : C.action (p * τ K) = C.T * C.action p := by
  rw [right_τ,← left_τ,C.action_scalar_left]

theorem action_head (p : P K) : C.action (head p) = head p := by
  simp only [head,liftPoints,map_sum,C.action_smul,C.action_vertex]

end Change

end Ordered

end Disk

end Moment

end HigherReconstruction.D5Contact.Formal.Geometry
