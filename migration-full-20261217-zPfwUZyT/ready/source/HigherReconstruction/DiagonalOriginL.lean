import HigherReconstruction.DiagonalPeriodResidual
import HigherReconstruction.DiagonalActionsLinear
import HigherReconstruction.DiagonalTracePairing

/-!
# Reduction modulo both coordinate blocks, retaining both periods
-/
namespace HigherReconstruction.DiagonalOrdinary
noncomputable section
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization
open DiagonalWeights DiagonalCurved DiagonalRect DiagonalExterior ExteriorFiniteBasis
open DiagonalMixed DiagonalScalar
open scoped Classical
universe u v
variable {k : Type u} {I : Type v} [Field k] [Fintype I]
open DiagonalTower DiagonalRight DiagonalPhi
variable {F : P k I} {b : I → P k I} (hb : Splits F b)
open DiagonalTensor Side
open DiagonalPoint DiagonalResidue

abbrev mixedRing (k : Type*) [Field k] := Periodic (Periodic k)
abbrev smallL (k I : Type*) [Field k] [Fintype I] :
    End (Coeff k I) I →+* End (Periodic k) I := changeRing I (originL k I)

theorem originL_iff (s : S k I) : originL k I s = 0 ↔ modI k I s = 0 := by
  constructor
  · intro h
    have hs : (∑ n ∈ s.support, AddMonoidAlgebra.single n (s n)) = s := Finsupp.sum_single s
    rw [← hs,map_sum]
    apply Finset.sum_eq_zero
    intro n _
    have ha : s n ∈ maximal k I := by
      rw [zero_box,← originL_coeff,h]
      rfl
    change Ideal.Quotient.mk (ideal k I) (AddMonoidAlgebra.single n (s n)) = 0
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    have hx := Ideal.mul_mem_right (AddMonoidAlgebra.single n (1 : Coeff k I))
      (ideal k I) (Ideal.mem_map_of_mem put ha)
    change AddMonoidAlgebra.single 0 (s n) * AddMonoidAlgebra.single n (1 : Coeff k I)
      ∈ ideal k I at hx
    rwa [AddMonoidAlgebra.single_mul_single,zero_add,mul_one] at hx
  · intro h
    apply Finsupp.ext
    intro n
    rw [originL_coeff]
    exact (zero_box _).mp (DiagonalResidue.coeff_zero h n)

omit [Fintype I] in
theorem originL_mono {n : ℤ} {s : S k I} (h : Mono n s) : Mono n (originL k I s) := by
  intro q hq
  rw [originL_coeff,h q hq,map_zero]

theorem smallL_push (t : Side) (x : ordinary k I) :
    smallL k I (t.push k I x) = changeRing I (embedPeriod k t) (small k I x) := by
  apply coeffs_ext
  intro i j
  rw [smallL,Side.push,change_coeffs,change_coeffs,origin_push,
    change_coeffs,small_entry]

theorem Y_small (h : ∀ i, constantCoeff (b i) = 0) (x : End (Coeff k I) I) :
    smallL k I ((Y hb).D x) = 0 := by
  rw [mixed_D,mixed_apply,(smallL k I).map_sub,(smallL k I).map_mul,(smallL k I).map_mul,
    smallL_push,smallL_push,small_D h,(changeRing I _).map_zero,(changeRing I _).map_zero,
    zero_mul,mul_zero,sub_zero]

set_option maxHeartbeats 540000 in
set_option synthInstance.maxHeartbeats 90000 in
theorem smallL_linear (f : Module.End (S k I) (End (Coeff k I) I)) (x : End (Coeff k I) I)
    (hx : smallL k I x = 0) : smallL k I (f x) = 0 := by
  let E := units (S k I) I
  have he : ∀ i j, originL k I (E.repr x (i,j)) = 0 := by
    intro i j
    rw [show E.repr x (i,j) = coeffs x i j from DiagonalPoint.end_coords _ x i j,← change_coeffs]
    change coeffs (smallL k I x) _ _ = 0
    rw [hx]
    simp [coeffs]
  rw [← E.sum_repr x,map_sum,map_sum (smallL k I)]
  apply Finset.sum_eq_zero
  rintro ⟨i,j⟩ _
  rw [map_smul,smallL,change_smul,he,zero_smul]

#print axioms originL_iff
#print axioms Y_small
#print axioms smallL_linear
end
end HigherReconstruction.DiagonalOrdinary
