import HigherReconstruction.LaurentEvaluateOne
import HigherReconstruction.DiagonalOrdinaryOrigin

/-! On the actual normalized Laurent ring of the closed-point
factorization, taking the base origin commutes with evaluation of
the periodic unit at one. This is the original evalOne used in the
literal parity-fold matrix, not a replacement evaluation. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open MvPowerSeries FormalDiagonalHessian DiagonalOrdinary LaurentEvaluateOne
universe u
variable {k I : Type u} [Field k]

theorem literalPointOrigin_evalOne_comm31 (z : DiagonalTower.Periodic (P k I)) :
    constantCoeff (evalOne (P k I) z) = evalOne k (origin k I z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | single n a =>
    change constantCoeff (evalOne (P k I) (AddMonoidAlgebra.single n a)) =
      evalOne k (origin k I (AddMonoidAlgebra.single n a))
    simp only [evalOne_single,origin_single]
  | add x y hx hy => simp only [map_add,hx,hy]

#print axioms literalPointOrigin_evalOne_comm31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
