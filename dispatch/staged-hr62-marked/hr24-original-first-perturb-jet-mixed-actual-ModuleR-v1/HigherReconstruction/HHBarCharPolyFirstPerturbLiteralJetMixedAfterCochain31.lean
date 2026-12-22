import HigherReconstruction.HHBarCharPolyFirstPerturbLiteralJetMixedAfterSquare31

/-! The exact original after pair is a cochain in either incoming
color, with the checked same-W mixed differential and its true square. -/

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

def originalFirstPerturbLiteralJetMixedAfterCochain31
    (M : Omission T b) (h : S ⊆ T) {N : Twist (base M h)}
    (hP : Perturb (Twist.empty (base M h)) N
      (sectionP (_root_.Polynomial.X : _root_.Polynomial k) u) (sectionP 1 v))
    (i : Bool) (J : ℕ) :
    DiagonalTower.Cochain (RelativeJetRing k J) where
  X n := originalFirstPerturbLiteralJetMixedPairTerm31 M h i J n
  group n := inferInstanceAs (AddCommGroup (originalFirstPerturbLiteralJetMixedPairTerm31 M h i J n))
  module n := inferInstanceAs
    (Module (RelativeJetRing k J) (originalFirstPerturbLiteralJetMixedPairTerm31 M h i J n))
  d n := originalFirstPerturbLiteralJetMixedAfterD31 M h hP i J n
  dd n z := originalFirstPerturbLiteralJetMixedAfterD_sq31 M h hP i J n z

#print axioms originalFirstPerturbLiteralJetMixedAfterCochain31
end HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family
