import HigherReconstruction.D5GeoOrderedDescent
import HigherReconstruction.D5GeoContextInitial

/-!
# The cost of commuting the ordered time variable through a prefix

[T,Uⱼ] vanishes in the target. Its initial quadratic term also vanishes
since τ is central. Thus it has at least one surrounding letter in every
jet. This extra letter is essential to obtain a strict improvement.
-/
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

namespace Change
variable (C : Change K) {b : Weyl.Vec (Base K)} {N : ℕ}
  (hc : C.Central b) (low : ∀ i, b i ∈ ideal K ^ 2) (hN : 3 ≤ N)

include hc low hN in
theorem commutator (j : Edge) :
    C.T*C.U j-C.U j*C.T ∈ context b N 1 := by
  apply high_context low hN
  · apply original
    rw [← vanish]
    rw [map_sub,map_mul,map_mul,sub_eq_zero]
    exact (hc _).symm
  have h := product C.delta (C.U_small j)
  have g := product (C.U_small j) C.delta
  rw [sub_mul,left_τ] at h
  rw [mul_sub,right_τ] at g
  simpa only [sub_sub_sub_cancel_right] using (L K 3).sub_mem h g

def discrepancy (j : Edge) : P K →+ P K where
  toFun p := C.action (arrow j*p)-C.U j*C.action p
  map_zero' := by simp
  map_add' _ _ := by simp only [mul_add,map_add,add_sub_add_comm]

theorem discrepancy_apply (j : Edge) (p : P K) :
    C.discrepancy j p = C.action (arrow j*p)-C.U j*C.action p := rfl

theorem discrepancy_time (j : Edge) (p : P K) :
    C.discrepancy j (τ K*p) =
      C.T*C.discrepancy j p + (C.T*C.U j-C.U j*C.T)*C.action p := by
  rw [discrepancy_apply,← mul_assoc,right_τ,← left_τ,mul_assoc,
    action_scalar_left,action_scalar_left,discrepancy_apply]
  simp only [mul_sub,sub_mul,mul_assoc]
  abel

theorem discrepancy_suffix (j i : Edge) (p : P K) :
    C.discrepancy j (p*arrow i) = C.discrepancy j p * C.U i := by
  rw [discrepancy_apply,← mul_assoc,action_right_arrow,action_right_arrow,
    ← mul_assoc,discrepancy_apply,sub_mul]

include hc low hN in
theorem prefix_error (j : Edge) {p : P K} {n : ℕ} (h : p ∈ L K n) :
    C.discrepancy j p ∈ context b N n := by
  induction n generalizing p with
  | zero =>
    apply original
    rw [← vanish,discrepancy_apply,map_sub,map_mul (π (ideal K) b) (C.U j) (C.action p),sub_eq_zero]
    have e := C.multiplicative b hc (arrow j) p
    rw [act_apply,act_apply,act_apply,action_arrow] at e
    exact e
  | succ n ih =>
    obtain ⟨r,u,hr,hu,e⟩ := right_split h
    rw [e,map_add,map_sum,discrepancy_time]
    refine Submodule.add_mem _ (Submodule.add_mem _ (attach_left C.T_small (ih hr)) ?_)
      (Submodule.sum_mem _ ?_)
    · rw [Nat.add_comm n]
      exact attach_many_right (C.commutator hc low hN j) (C.filtered hr)
    intro i _
    rw [discrepancy_suffix]
    exact attach_right (ih (hu i)) (C.U_small i)

end Change

end Ordered

end Disk

end Moment

end HigherReconstruction.D5Contact.Formal.Geometry
