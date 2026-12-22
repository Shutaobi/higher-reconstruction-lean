import HigherReconstruction.D5GeoParameterChange
import HigherReconstruction.D5GeoCutLevel

/-! # The leading parameters and the order of the correction -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry

namespace Moment
open CompletedQuotient
open CompletedGinzburg (finish finish_append composable_append)
open CompletedPathProduct (coeffs sumCuts sumCuts_only_first sumCuts_only_last)

namespace Disk
open GenericDoubleRoot Singular
variable {K : Type*} [Field K]

theorem coeff_test (a : Base K) (n : ℕ) :
    a ∈ ideal K ^ n ↔ ∀ j, j < n → PowerSeries.coeff j a = 0 := by
  rw [ideal,Ideal.span_singleton_pow,Ideal.mem_span_singleton]
  exact PowerSeries.X_pow_dvd_iff

theorem low (c : K) (i : V) : Weyl.diskArc c i ∈ ideal K ^ 2 := by
  rw [ideal,Ideal.span_singleton_pow,Ideal.mem_span_singleton]
  exact divides c i

def leading (K : Type*) [Field K] : Weyl.Vec K := fun i => (Weyl.α i:K)

def HasLeading (a : Weyl.Vec (Base K)) (β : Weyl.Vec K) : Prop :=
  ∀ i, a i - PowerSeries.C (β i)*t^2 ∈ ideal K ^ 3

theorem has_leading (c : K) : HasLeading (Weyl.diskArc c) (leading K) := by
  intro i
  rw [coeff_test]
  intro j hj
  rw [map_sub,t,PowerSeries.coeff_C_mul_X_pow]
  by_cases e : j = 2
  · subst j;rw [Weyl.leading];simp [leading]
  · have l : j < 2 := by omega
    rw [(coeff_test _ _).mp (low c i) j l];simp [e]

variable [CharZero K]

theorem nondegenerate : Weyl.momentE (leading K) ≠ 0 := by
  intro h
  have hh := congrFun h 0
  norm_num [Weyl.momentE,leading,Weyl.α] at hh

omit [CharZero K] in
theorem cycle_level (c : K) : cycle c ∈ cut (ideal K) (Weyl.diskArc c) 6 :=
  high_cycle _ _ _ (low c)

theorem T_level (c : K) :
    (T c : Target K) - algebraMap (Base K) (Target K) t ∈ cut (ideal K) (x K) 6 := by
  have h : (T c : Target K) = algebraMap (Base K) (Target K) t + factor c • cycle (0:K) := by
    rw [T,Subalgebra.coe_add,coe_correct];rfl
  rw [h,add_sub_cancel_left]
  exact (cut (ideal K) (x K) 6).smul_mem _ (cycle_level _)

theorem all_lift_inputs (c : K) :
    HasLeading (x K) (leading K) ∧ HasLeading (Weyl.diskArc c) (leading K) ∧
    Weyl.momentE (leading K) ≠ 0 ∧
    (T c : Target K) - algebraMap (Base K) (Target K) t ∈ cut (ideal K) (x K) 6 ∧
    tr₀ K (evaluated c) = 0 :=
  ⟨has_leading 0,has_leading c,nondegenerate,T_level c,lift_condition c⟩


end Disk

end Moment

end HigherReconstruction.D5Contact.Formal.Geometry
