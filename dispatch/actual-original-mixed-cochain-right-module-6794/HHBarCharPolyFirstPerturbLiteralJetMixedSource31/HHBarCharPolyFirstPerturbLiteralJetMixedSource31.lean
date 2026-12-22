import HigherReconstruction.DiagonalRightAction
import HigherReconstruction.HHBarCharPolyJetProduct31

/-! The original two-object source of the native literal jet right
action. The arrows, units and multiplication are the existing actual
polynomial quotients, in their original directions. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family

open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
  CompletedDiagonalFormal CompletedDiagonalSpecialization DiagonalWeights DiagonalCurved
  DiagonalRect DiagonalExterior ExteriorFiniteBasis DiagonalMixed DiagonalScalar DiagonalTower
  DiagonalOrdinary DiagonalRegularCoefficients DiagonalEnd
open HigherReconstruction.Characteristic.DiagonalBar.Prism

universe u v
variable {k : Type u} {I : Type v} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
  {b : I → P k I} {T S : Finset I}

def originalFirstPerturbLiteralJetMixedSource31
    (M : Omission T b) (h : S ⊆ T) (J : ℕ) :
    DiagonalRight.Source (RelativeJetRing k J) where
  Obj := Bool
  arrows i j := M.literalPolyJetArrows31 S h i j J
  unit i := M.literalPolyJetUnit31 S h i J
  mul {i j l} p q x y := M.literalPolyJetPMul31 S h i j l J (rfl : p + q = p + q) x y

#print axioms originalFirstPerturbLiteralJetMixedSource31
end HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family
