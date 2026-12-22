import HigherReconstruction.HHBarCharPolyFirstPerturbLiteralJetMixedSource31
import HigherReconstruction.HHBarCharPolyFirstPerturbLiteralJetMixedAfterCochain31
import HigherReconstruction.HHBarCharPolyFirstPerturbLiteralJetMixedAfterLeibniz31
import HigherReconstruction.HHBarCharPolyFirstPerturbLiteralJetMixedRightFieldLaws31

/-! The actual original first after join as a right dg module on the
literal original Bool source. This packages only independently verified
maps and laws; it does not identify the partial twist with the final
twisted object or prove a thick or Hochschild comparison. -/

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

open HigherReconstruction.Characteristic.Envelope (Twist)
open HigherReconstruction.Characteristic.Envelope.Twist (Perturb)

variable {u v : End k I}

def originalFirstPerturbLiteralJetMixedAfterModuleR31
    (M : Omission T b) (h : S ⊆ T) {N : Twist (base M h)}
    (hP : Perturb (Twist.empty (base M h)) N
      (sectionP (_root_.Polynomial.X : _root_.Polynomial k) u) (sectionP 1 v))
    (J : ℕ) :
    DiagonalRight.ModuleR (originalFirstPerturbLiteralJetMixedSource31 M h J) where
  c i := originalFirstPerturbLiteralJetMixedAfterCochain31 M h hP i J
  act {i j} n q t e := originalFirstPerturbLiteralJetMixedRightBilinear31 M h i j J n q t e
  unital i n z := originalFirstPerturbLiteralJetMixedRightBilinear_unit31 M h i J n z
  assoc {i j l} n q r z g f := originalFirstPerturbLiteralJetMixedRightBilinear_assoc31 M h i j l J n q r z g f
  leibniz {i j} n q z f := originalFirstPerturbLiteralJetMixedAfterD_right_leibniz31 M h hP i j J n q z f

#print axioms originalFirstPerturbLiteralJetMixedAfterModuleR31
end HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family
