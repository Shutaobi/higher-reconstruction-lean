import HigherReconstruction.DiagonalAmbientHomDerivative
import HigherReconstruction.DiagonalTargetPoint

/-! # Differentiate the actual curvature square
This is the empty-word correction on every framed probe over the
literal chart curvature u F. Only closure of this degree-one arrow
is established; no whole Hochschild cocycle or class is asserted.
-/
noncomputable section

namespace HigherReconstruction.PointRecovery.Morita.Z2
open Characteristic.Upper DiagonalRight DiagonalWeights
  FormalDiagonalHessian FormalSeriesPartial DiagonalPowerBoxes LaurentEvaluateOne

universe u v
variable {k : Type u} [Field k] {I : Type v} [DecidableEq I] {F : P k I}

set_option maxHeartbeats 680000
set_option maxRecDepth 5000

omit [DecidableEq I] in
/-- In degree two the image of the actual D squared is F times the
identity matrix: the period has been read, not identified at all degrees. -/
theorem chart_square_matrix (U : Probe (R k I) (PointRecovery.curvature F))
    [DecidableEq U.frame.idx] :
    matrix (op (show (1 : ℤ)+1=2 by decide) (odd U) (odd U)) =
      F • (1 : Matrix U.frame.idx U.frame.idx (R k I)) := by
  ext a b : 1
  rw [value,Matrix.smul_apply,← identity U,value]
  change evalOne (R k I) (U.frame.b.repr (U.obj.D (U.obj.D (U.frame.b b))) a) =
    F • evalOne (R k I) (U.frame.b.repr (U.frame.b b) a)
  rw [U.obj.square,map_smul,Finsupp.smul_apply,smul_eq_mul,map_mul]
  simp only [PointRecovery.curvature,evalOne_single,smul_eq_mul]

omit [DecidableEq I] in
private theorem chart_matrix_zero (U : Probe (R k I) (PointRecovery.curvature F)) (n : ℤ) :
    matrix (0 : Ar U U n) = 0 :=
  congrArg Subtype.val ((read U U n).map_zero)

/-- The omitted direction annihilates F. Therefore it annihilates
the actual degree-two arrow D², by faithfulness in that degree. -/
theorem differentiate_chart_square (j : I) (U : Probe (R k I) (PointRecovery.curvature F))
    (hj : coordDeriv (R:=k) j F = 0) :
    differentiate (coordDeriv (R:=k) j)
      (op (show (1 : ℤ)+1=2 by decide) (odd U) (odd U)) = 0 := by
  classical
  apply injective
  rw [differentiate_matrix,chart_square_matrix,chart_matrix_zero]
  ext a b : 1
  by_cases h : a = b
  · simp [Matrix.one_apply,Matrix.smul_apply,smul_eq_mul,h,hj]
  · simp [Matrix.one_apply,Matrix.smul_apply,smul_eq_mul,h]

/-- This is the graded commutator differential of the correction,
using the actual composition-product rule of the derivative. -/
theorem chart_correction_closed (j : I) (U : Probe (R k I) (PointRecovery.curvature F))
    (hj : coordDeriv (R:=k) j F = 0) :
    (H U U).d 1 (differentiate (coordDeriv (R:=k) j) (odd U)) = 0 := by
  have h := differentiate_chart_square j U hj
  rw [differentiate_comp] at h
  have hOdd (x : Ar U U 2) : twist (1 : ℤ) x = -x := by
    unfold twist
    exact if_neg (by decide)
  rw [formula,hOdd,sub_neg_eq_add]
  exact (add_comm _ _).trans h

/-- The sign in the paper's zero-ary term is minus the derivative
of the internal differential. -/
def chartArityZeroCorrection (j : I) (U : Probe (R k I) (PointRecovery.curvature F)) :
    Ar U U 1 :=
  -differentiate (coordDeriv (R:=k) j) (odd U)

theorem chart_arity_zero_closed (j : I) (U : Probe (R k I) (PointRecovery.curvature F))
    (hj : coordDeriv (R:=k) j F = 0) :
    (H U U).d 1 (chartArityZeroCorrection j U) = 0 := by
  rw [chartArityZeroCorrection,map_neg,chart_correction_closed j U hj,neg_zero]

#print axioms chart_square_matrix
#print axioms differentiate_chart_square
#print axioms chart_correction_closed
#print axioms chart_arity_zero_closed
end HigherReconstruction.PointRecovery.Morita.Z2
end
