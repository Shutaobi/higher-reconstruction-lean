import Mathlib.RingTheory.LocalRing.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Finite local-ring argument without commutativity or finite dimensionality
-/
noncomputable section
namespace HigherReconstruction.PointRecovery.KS
variable {R : Type*} [Ring R] [IsLocalRing R]

theorem local_sum {a b : R} (h : IsUnit (a+b)) : IsUnit a ∨ IsUnit b := by
  obtain ⟨u,e⟩ := h
  have t : a*(↑u⁻¹ : R)+b*(↑u⁻¹ : R)=1 := by rw [← add_mul,← e,Units.mul_inv]
  have lift (x : R) (hx : IsUnit (x*(↑u⁻¹ : R))) : IsUnit x := by
    have hh := hx.mul u.isUnit
    rwa [mul_assoc,Units.inv_mul,mul_one] at hh
  exact (IsLocalRing.isUnit_or_isUnit_of_add_one t).imp (lift a) (lift b)

theorem unit_component {B : Type*} (s : Finset B) (f : B → R)
    (h : IsUnit (∑ i ∈ s, f i)) : ∃ i ∈ s, IsUnit (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at h
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi] at h
    rcases local_sum h with a|b
    · exact ⟨i,Finset.mem_insert_self _ _,a⟩
    obtain ⟨j,hj,c⟩ := ih b
    exact ⟨j,Finset.mem_insert_of_mem hj,c⟩

theorem local_projection {a : R} (ha : a*a=a) (e : a ≠ 0) : a=1 := by
  rcases IsLocalRing.isUnit_or_isUnit_of_add_one (show a+(1-a)=1 by abel) with h|h
  · exact h.mul_left_cancel (ha.trans (mul_one _).symm)
  · have t : a*(1-a)=0 := by rw [mul_sub,mul_one,ha,sub_self]
    exact (e (h.mul_right_cancel (t.trans (zero_mul _).symm))).elim

#print axioms unit_component
#print axioms local_projection
end HigherReconstruction.PointRecovery.KS
end
