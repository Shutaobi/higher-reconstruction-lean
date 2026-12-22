import HigherReconstruction.DiagonalGradedExpand
import HigherReconstruction.DiagonalGradedClifford
import HigherReconstruction.DiagonalStabilization
import HigherReconstruction.CorrectedLiftProduct

/-! # Actual mixed Clifford generators have weights −1 and +1 -/
namespace HigherReconstruction.DiagonalWord
noncomputable section
open CompletedDiagonalOperators CompletedDiagonalCliffordMap CompletedDiagonalFormal
open CompletedDiagonalSpecialization CompletedDiagonalSymbol CompletedMixedReduction
open CompletedMixedCoordinates CorrectedCycleLifts CorrectedLiftProduct
open FormalDiagonalHessian FormalSeriesPartial KoszulHessian SpecializedDiagonalWeights
open DiagonalWeights DiagonalEnd
universe u v
variable {k : Type u} {I : Type v} [Field k] [Fintype I] [DecidableEq I]

inductive Letter (k I : Type*) [Field k] [DecidableEq I] : ℤ → MixedVectors k I → Prop where
  | create (i : Option I) : Letter k I (-1) (Pi.single i 1,0)
  | correct (i : Option I) : Letter k I 1 (0,LinearMap.proj i)

inductive Axis (k I : Type*) [Field k] [DecidableEq I] : ℤ → TargetVectors k I → Prop where
  | coord (i : Option I) : Axis k I 1 (Pi.single i 1)

variable (F : P k I)

omit [DecidableEq I] in
theorem hEntry_zero (i j : Option I) : Mono 0 (hEntry (embedPotential F) i j) := by
  cases i <;> cases j <;> first | exact Mono.zero _ | exact Mono.base _

theorem shift_correct (i j : Option I) :
    Mono 2 (shifted period (corr (embedPotential F)) (0,LinearMap.proj i) j) := by
  rw [shifted_apply,corr_basis,zero_sub,Pi.neg_apply,Pi.smul_apply,smul_eq_mul]
  have hu : Mono 2 (period (k := k) (I := I)) := Mono.single _ _ (by decide)
  exact (hu.mul (hEntry_zero F i j)).neg

theorem generator_degree {n : ℤ} {v : MixedVectors k I} (h : Letter k I n v) :
    deg n (generator period (corr (embedPotential F)) v) := by
  cases h with
  | create i =>
    rw [generator_apply,shifted_apply,map_zero,smul_zero,sub_zero,map_zero,add_zero]
    exact DiagonalMixed.wedge_wt _ (DiagonalMixed.basis_zero _ i)
  | correct i =>
    rw [generator_apply,add_comm]
    exact factorization_pi _ _ (fun _ hx => hx i) (shift_correct F i)

theorem pair_degree {n m : ℤ} {v u : MixedVectors k I}
    (h : Letter k I n v) (g : Letter k I m u) :
    Mono (n+m) (mixedBilin period (corr (embedPotential F)) v u) := by
  cases h with
  | create i => exact Mono.zero _
  | correct i =>
    change Mono (1+m) (shifted period (corr (embedPotential F)) u i)
    cases g with
    | create j =>
      rw [shifted_apply,map_zero,smul_zero,sub_zero]
      exact DiagonalMixed.basis_zero _ _ _
    | correct j => exact shift_correct F j i

theorem quantized {n : ℤ} {z : Ext (S k I) (MixedVectors k I)}
    (h : Form (Letter k I) n z) : deg n ((diagonalSymbol F).symm z) :=
  quantize _ _ _ _ _ (symm_one period (corr (embedPotential F)))
    (symm_step period (corr (embedPotential F))) (generator_degree F) (pair_degree F) h

#print axioms quantized
#print axioms generator_degree
#print axioms pair_degree
end
end HigherReconstruction.DiagonalWord
