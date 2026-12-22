import HigherReconstruction.HHBarCharPolyFirstPerturbLiteralJetMixedUpperLeibniz31
import HigherReconstruction.HHBarCharPolyFirstPerturbLiteralJetMixedRightBilinear31

/-! First projection of the signed right differential identity for the
actual coefficient-first mixed action and the original partial twist.
The next-degree lower entry is irrelevant to this projection. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family

open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
  CompletedDiagonalFormal CompletedDiagonalSpecialization DiagonalWeights DiagonalCurved
  DiagonalRect DiagonalExterior ExteriorFiniteBasis DiagonalMixed DiagonalScalar DiagonalTower
  DiagonalOrdinary DiagonalRegularCoefficients DiagonalEnd
open HigherReconstruction.Characteristic.Envelope (Twist)
open HigherReconstruction.Characteristic.DiagonalBar.Prism

universe u v
variable {k : Type u} {I : Type v} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
  {b : I → P k I} {T S : Finset I}

/-- On the same pair and same original mixed action, the upper entry has
the right Leibniz rule. The two actions on the right land in the same
literal degree, and there is no requirement on the auxiliary lower value. -/
theorem originalFirstPerturbLiteralJetMixedFirst_right_leibniz31
    (M : Omission T b) (h : S ⊆ T) (W : Twist (base M h))
    (i j : Bool) (J : ℕ) (n m : ℤ)
    (z : M.literalPolyJetHomTerm31 S h j false J n ×
      M.literalPolyJetHomTerm31 S h j false J (n - 1))
    (c : M.literalPolyJetHomTerm31 S h i j J m)
    (nextLower : M.literalPolyJetHomTerm31 S h j false J (n + 1 - 1)) :
    originalFirstPerturbLiteralJetMixedUpper31 M h W i J (n + m)
        (originalFirstPerturbLiteralJetMixedRightBilinear31 M h i j J n m (n + m) rfl c z).1 =
      (originalFirstPerturbLiteralJetMixedRightBilinear31 M h i j J (n + 1) m (n + m + 1)
        (show (n + 1) + m = n + m + 1 by omega) c
        (originalFirstPerturbLiteralJetMixedUpper31 M h W j J n z.1, nextLower)).1 +
      _root_.HigherReconstruction.DiagonalWeights.twist n
        (originalFirstPerturbLiteralJetMixedRightBilinear31 M h i j J n (m + 1) (n + m + 1)
          (show n + (m + 1) = n + m + 1 by omega)
          ((M.literalPolyJetArrows31 S h i j J).d m c) z).1 := by
  simpa only [originalFirstPerturbLiteralJetMixedRightBilinear_eval31] using
    (originalFirstPerturbLiteralJetMixedUpper_right_leibniz31 M h W i j J n m z.1 c)

#print axioms originalFirstPerturbLiteralJetMixedFirst_right_leibniz31
end HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family
