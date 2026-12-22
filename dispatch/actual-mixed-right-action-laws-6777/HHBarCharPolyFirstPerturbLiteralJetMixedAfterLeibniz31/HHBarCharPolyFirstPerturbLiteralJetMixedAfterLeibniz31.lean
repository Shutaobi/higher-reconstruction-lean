import HigherReconstruction.HHBarCharPolyFirstPerturbLiteralJetMixedAfterD31
import HigherReconstruction.HHBarCharPolyFirstPerturbLiteralJetMixedFirstLeibniz31
import HigherReconstruction.HHBarCharPolyFirstPerturbLiteralJetMixedAfterLowerLeibniz31
import HigherReconstruction.DiagonalRightCone

/-! The genuine pair right Leibniz identity for the original same-W after
differential and the coefficient-first action on all original Bool paths.
This uses the existing two projections, not a new square-zero claim. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family

open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
  CompletedDiagonalFormal CompletedDiagonalSpecialization DiagonalWeights DiagonalCurved
  DiagonalRect DiagonalExterior ExteriorFiniteBasis DiagonalMixed DiagonalScalar DiagonalTower
  DiagonalOrdinary DiagonalRegularCoefficients DiagonalEnd
open HigherReconstruction.Characteristic.Envelope (Twist)
open HigherReconstruction.Characteristic.Envelope.Twist (Perturb)
open HigherReconstruction.Characteristic.DiagonalBar.Prism

universe u v
variable {k : Type u} {I : Type v} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
  {b : I → P k I} {T S : Finset I} {u v : End k I}

theorem originalFirstPerturbLiteralJetMixedAfterD_right_leibniz31
    (M : Omission T b) (h : S ⊆ T) {N : Twist (base M h)}
    (hP : Perturb (Twist.empty (base M h)) N
      (sectionP (_root_.Polynomial.X : _root_.Polynomial k) u) (sectionP 1 v))
    (i j : Bool) (J : ℕ) (n m : ℤ)
    (z : originalFirstPerturbLiteralJetMixedPairTerm31 M h j J n)
    (c : M.literalPolyJetHomTerm31 S h i j J m) :
    originalFirstPerturbLiteralJetMixedAfterD31 M h hP i J (n + m)
        (originalFirstPerturbLiteralJetMixedRightBilinear31 M h i j J n m (n + m) rfl c z) =
      originalFirstPerturbLiteralJetMixedRightBilinear31 M h i j J (n + 1) m (n + m + 1)
        (show (n + 1) + m = n + m + 1 by omega) c
        (originalFirstPerturbLiteralJetMixedAfterD31 M h hP j J n z) +
      _root_.HigherReconstruction.DiagonalWeights.twist n
        (originalFirstPerturbLiteralJetMixedRightBilinear31 M h i j J n (m + 1) (n + m + 1)
          (show n + (m + 1) = n + m + 1 by omega)
          ((M.literalPolyJetArrows31 S h i j J).d m c) z) := by
  let w := originalFirstPerturbLiteralJetMixedRightBilinear31 M h i j J n m (n + m) rfl c z
  let t := originalFirstPerturbLiteralJetMixedUpper31 M h N j J n z.1
  let a := originalFirstPerturbLiteralJetMixedAttach31 M h hP j J n z.1 +
    originalFirstPerturbLiteralJetMixedLower31 M h N j J n z.2
  let R : originalFirstPerturbLiteralJetMixedPairTerm31 M h j J (n + 1) →ₗ[RelativeJetRing k J]
      originalFirstPerturbLiteralJetMixedPairTerm31 M h i J (n + m + 1) :=
    originalFirstPerturbLiteralJetMixedRightBilinear31 M h i j J (n + 1) m (n + m + 1)
      (show (n + 1) + m = n + m + 1 by omega) c
  let r := R (t, a)
  let s := originalFirstPerturbLiteralJetMixedRightBilinear31 M h i j J n (m + 1) (n + m + 1)
      (show n + (m + 1) = n + m + 1 by omega) ((M.literalPolyJetArrows31 S h i j J).d m c) z
  have hF : originalFirstPerturbLiteralJetMixedUpper31 M h N i J (n + m) w.1 =
      r.1 + _root_.HigherReconstruction.DiagonalWeights.twist n s.1 :=
    originalFirstPerturbLiteralJetMixedFirst_right_leibniz31 M h N i j J n m z c a
  have hS : originalFirstPerturbLiteralJetMixedAttach31 M h hP i J (n + m) w.1 +
      originalFirstPerturbLiteralJetMixedLower31 M h N i J (n + m) w.2 =
      r.2 + _root_.HigherReconstruction.DiagonalWeights.twist n s.2 := by
    simpa only [w, r, R, a, s, originalFirstPerturbLiteralJetMixedRightBilinear_eval31] using
      (originalFirstPerturbLiteralJetMixedAfterLower_right_leibniz31 M h hP i j J n m z.1 z.2 c)
  have hEta : s = (s.1, s.2) := Prod.ext rfl rfl
  have hTw : _root_.HigherReconstruction.DiagonalWeights.twist n s =
      (_root_.HigherReconstruction.DiagonalWeights.twist n s.1,
        _root_.HigherReconstruction.DiagonalWeights.twist n s.2) :=
    (congrArg (_root_.HigherReconstruction.DiagonalWeights.twist n) hEta).trans
      (DiagonalRight.twist_pair n s.1 s.2)
  have hR : R (originalFirstPerturbLiteralJetMixedAfterD31 M h hP j J n z) = r :=
    congrArg (fun y : originalFirstPerturbLiteralJetMixedPairTerm31 M h j J (n + 1) =>
      R y) (originalFirstPerturbLiteralJetMixedAfterD_apply31 M h hP j J n z)
  calc
    _ = (originalFirstPerturbLiteralJetMixedUpper31 M h N i J (n + m) w.1,
        originalFirstPerturbLiteralJetMixedAttach31 M h hP i J (n + m) w.1 +
          originalFirstPerturbLiteralJetMixedLower31 M h N i J (n + m) w.2) :=
      originalFirstPerturbLiteralJetMixedAfterD_apply31 M h hP i J (n + m) w
    _ = (r.1 + _root_.HigherReconstruction.DiagonalWeights.twist n s.1,
        r.2 + _root_.HigherReconstruction.DiagonalWeights.twist n s.2) := Prod.ext hF hS
    _ = r + _root_.HigherReconstruction.DiagonalWeights.twist n s :=
      ((congrArg (fun y : originalFirstPerturbLiteralJetMixedPairTerm31 M h i J (n + m + 1) =>
        r + y) hTw).trans (Prod.ext rfl rfl)).symm
    _ = _ := congrArg (fun y : originalFirstPerturbLiteralJetMixedPairTerm31 M h i J (n + m + 1) =>
      y + _root_.HigherReconstruction.DiagonalWeights.twist n s) hR.symm

#print axioms originalFirstPerturbLiteralJetMixedAfterD_right_leibniz31
end HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family
