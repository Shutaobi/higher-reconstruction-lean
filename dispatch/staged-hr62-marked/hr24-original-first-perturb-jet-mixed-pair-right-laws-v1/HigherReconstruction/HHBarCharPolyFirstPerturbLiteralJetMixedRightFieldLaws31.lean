import HigherReconstruction.HHBarCharPolyFirstPerturbLiteralJetMixedRightBilinear31
import HigherReconstruction.HHBarCharPolyJetMixedUnits31
import HigherReconstruction.HHBarCharPolyJetAssoc31

/-! The unit and associativity fields for the actual coefficient-first
mixed jet right action. These apply to the true incoming Bool arrows,
with no change of partial W or assumption about an after differential. -/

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

theorem originalFirstPerturbLiteralJetMixedRightBilinear_unit31
    (M : Omission T b) (h : S ⊆ T) (i : Bool) (J : ℕ) (n : ℤ)
    (z : M.literalPolyJetHomTerm31 S h i false J n ×
      M.literalPolyJetHomTerm31 S h i false J (n - 1)) :
    originalFirstPerturbLiteralJetMixedRightBilinear31 M h i i J n 0 n (add_zero n)
      (M.literalPolyJetUnit31 S h i J) z = z := by
  simp only [originalFirstPerturbLiteralJetMixedRightBilinear_eval31]
  exact Prod.ext (M.literalPolyJetPMul_unit31 S h i false J n z.1).2
    (M.literalPolyJetPMul_unit31 S h i false J (n - 1) z.2).2

theorem originalFirstPerturbLiteralJetMixedRightBilinear_assoc31
    (M : Omission T b) (h : S ⊆ T) (i j l : Bool) (J : ℕ) (n p q : ℤ)
    (z : M.literalPolyJetHomTerm31 S h l false J n ×
      M.literalPolyJetHomTerm31 S h l false J (n - 1))
    (c : M.literalPolyJetHomTerm31 S h j l J p)
    (f : M.literalPolyJetHomTerm31 S h i j J q) :
    originalFirstPerturbLiteralJetMixedRightBilinear31 M h i j J (n + p) q (n + p + q) rfl f
        (originalFirstPerturbLiteralJetMixedRightBilinear31 M h j l J n p (n + p) rfl c z) =
      originalFirstPerturbLiteralJetMixedRightBilinear31 M h i l J n (p + q) (n + p + q)
        (add_assoc n p q).symm (M.literalPolyJetPMul31 S h i j l J rfl c f) z := by
  simp only [originalFirstPerturbLiteralJetMixedRightBilinear_eval31]
  exact Prod.ext
    (M.literalPolyJetPMul_assoc31 S h i j l false J
      (rfl : n + p = n + p) (rfl : n + p + q = n + p + q) z.1 c f)
    (M.literalPolyJetPMul_assoc31 S h i j l false J
      (show (n - 1) + p = n + p - 1 by omega)
      (show (n + p - 1) + q = n + p + q - 1 by omega) z.2 c f)

#print axioms originalFirstPerturbLiteralJetMixedRightBilinear_unit31
#print axioms originalFirstPerturbLiteralJetMixedRightBilinear_assoc31
end HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family
