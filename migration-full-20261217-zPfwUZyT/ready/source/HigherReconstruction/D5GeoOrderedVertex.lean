import HigherReconstruction.D5GeoOrderedIteration

/-! # Constant scalars and the fixed primitive idempotents -/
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


theorem head_vertex (p : P K) (i : V) : head (p*e i) = head p * e i := by
  apply ext;intro v w
  rw [head,head,right,coeff_points,coeff_points,point,point,coef₀,coef₀,right]
  cases w <;> by_cases hv : v=i <;> simp [finish,hv]

theorem smaller_vertex (p : P K) (i : V) : smaller (p*e i) = smaller p * e i := by
  have z : shiftDown (0:Base K) = 0 := by apply PowerSeries.ext;intro n;simp [shiftDown]
  apply ext; intro v w
  rw [smaller,smaller,right,coeff_bundle,coeff_bundle]
  rw [right]
  cases w <;> by_cases hv : v=i <;> simp [finish,hv,z]

theorem vertex_shift (i : V) : smaller (e i : P K) = 0 := by
  have z (k : K) : shiftDown (PowerSeries.C k) = 0 := by
    apply PowerSeries.ext
    intro n
    simp [shiftDown]
  have z₀ : shiftDown (0:Base K) = 0 := by simpa using z 0
  have z₁ : shiftDown (1:Base K) = 0 := by simpa using z 1
  apply ext
  intro v w
  by_cases h : v=i <;> simp [smaller,coeff_bundle,coeff_e,h,z₀,z₁]

theorem vertex_head (i : V) : head (e i : P K) = e i := by
  apply ext
  intro v w
  simp [head,coeff_points,point,coef₀,coeff_e,ite_and]
  split <;> split <;> simp_all

theorem vertex_suffix (i : V) (j : Edge) : rstrip j (e i : P K) = 0 := by
  apply ext
  intro v w
  simp [read_suffix,coeff_e]

namespace Change
variable (C : Change K)

theorem iterate_smul (k : K) (n : ℕ) (p : P K) :
    C.iterate n (PowerSeries.C k • p) = PowerSeries.C k • C.iterate n p := by
  induction n generalizing p with
  | zero => simp [iterate]
  | succ n ih =>
    simp only [iterate,update_apply,smaller_smul,head_smul,rstrip_smul,ih,smul_add,
      mul_smul_comm,smul_mul_assoc,Finset.smul_sum]

theorem action_smul (k : K) (p : P K) :
    C.action (PowerSeries.C k • p) = PowerSeries.C k • C.action p := by
  apply eq_of_jets
  intro n
  have e := (F K n).sub_mem (C.close (PowerSeries.C k • p) n)
    ((F K n).smul_mem (PowerSeries.C k) (C.close p n))
  rw [iterate_smul,smul_sub,sub_sub_sub_cancel_right] at e
  exact e

theorem action_vertex (i : V) : C.action (e i) = e i := by
  rw [C.unfold_action]
  simp [vertex_head,vertex_shift,vertex_suffix]

theorem action_one : C.action 1 = 1 := by
  rw [← Moment.one]
  simp [action_vertex]

theorem U_vertex (j : Edge) (i : V) :
    C.U j * e i = if src (rev j) = i then C.U j else 0 := by
  by_cases h : src (rev j)=i
  · rw [if_pos h,← h,C.right]
  · rw [if_neg h,← C.right j,mul_assoc,orthogonal,if_neg h,mul_zero]

theorem action_right (i : V) (p : P K) : C.action (p*e i) = C.action p*e i := by
  apply eq_of_jets
  intro n
  induction n generalizing p with
  | zero => exact anywhere _
  | succ n ih =>
    rw [C.unfold_action (p*e i),C.unfold_action p,add_mul,add_mul,head_vertex,
      smaller_vertex,Finset.sum_mul,mul_assoc]
    have e (j : Edge) : C.action (rstrip j (p*e i)) * C.U j =
        C.action (rstrip j p) * C.U j * e i := by
      rw [rstrip_vertex,mul_assoc,U_vertex]
      split <;> simp
    simp only [e,add_sub_add_right_eq_sub,add_sub_add_left_eq_sub,← mul_sub]
    simpa only [Nat.add_comm 1 n] using product C.T_small (ih (smaller p))

end Change

end Ordered

end Disk

end Moment

end HigherReconstruction.D5Contact.Formal.Geometry
