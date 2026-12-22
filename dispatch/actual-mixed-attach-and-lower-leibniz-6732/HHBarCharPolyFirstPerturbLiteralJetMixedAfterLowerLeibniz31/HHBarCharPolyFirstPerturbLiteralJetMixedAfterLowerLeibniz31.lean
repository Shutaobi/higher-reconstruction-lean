import HigherReconstruction.HHBarCharPolyFirstPerturbLiteralJetMixedLowerLeibniz31
import HigherReconstruction.HHBarCharPolyFirstPerturbLiteralJetMixedAttach31

/-! Add the existing same attaching-entry right naturality to the verified
negative shift law. Only the lower coordinate of the after map is treated. -/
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

theorem originalFirstPerturbLiteralJetMixedAfterLower_right_leibniz31
    (M : Omission T b) (h : S ⊆ T) {N : Twist (base M h)}
    (hP : Perturb (Twist.empty (base M h)) N
      (sectionP (_root_.Polynomial.X : _root_.Polynomial k) u) (sectionP 1 v))
    (i j : Bool) (J : ℕ) (n m : ℤ)
    (x : M.literalPolyJetHomTerm31 S h j false J n)
    (y : M.literalPolyJetHomTerm31 S h j false J (n - 1))
    (c : M.literalPolyJetHomTerm31 S h i j J m) :
    originalFirstPerturbLiteralJetMixedAttach31 M h hP i J (n + m)
        (M.literalPolyJetPMul31 S h i j false J rfl x c) +
      originalFirstPerturbLiteralJetMixedLower31 M h N i J (n + m)
        (M.literalPolyJetPMul31 S h i j false J (show (n - 1) + m = n + m - 1 by omega) y c) =
    M.literalPolyJetPMul31 S h i j false J (show (n + 1 - 1) + m = n + m + 1 - 1 by omega)
        (originalFirstPerturbLiteralJetMixedAttach31 M h hP j J n x +
          originalFirstPerturbLiteralJetMixedLower31 M h N j J n y) c +
      _root_.HigherReconstruction.DiagonalWeights.twist n
        (M.literalPolyJetPMul31 S h i j false J
          (show (n - 1) + (m + 1) = n + m + 1 - 1 by omega)
          y ((M.literalPolyJetArrows31 S h i j J).d m c)) := by
  let a := originalFirstPerturbLiteralJetMixedAttach31 M h hP j J n x
  let l := originalFirstPerturbLiteralJetMixedLower31 M h N j J n y
  let R : M.literalPolyJetHomTerm31 S h j false J (n + 1 - 1) →ₗ[RelativeJetRing k J]
      M.literalPolyJetHomTerm31 S h i false J (n + m + 1 - 1) :=
    (M.literalPolyJetPMul31 S h i j false J (show (n + 1 - 1) + m = n + m + 1 - 1 by omega)).flip c
  let corr := _root_.HigherReconstruction.DiagonalWeights.twist n
    (M.literalPolyJetPMul31 S h i j false J (show (n - 1) + (m + 1) = n + m + 1 - 1 by omega)
      y ((M.literalPolyJetArrows31 S h i j J).d m c))
  have hA := originalFirstPerturbLiteralJetMixedAttach_right31 M h hP i j J n m x c
  have hL := originalFirstPerturbLiteralJetMixedLower_right_leibniz31 M h N i j J n m y c
  calc
    _ = R a + (R l + corr) := congrArg₂ (· + ·) hA hL
    _ = (R a + R l) + corr := (add_assoc _ _ _).symm
    _ = _ := congrArg (fun z : M.literalPolyJetHomTerm31 S h i false J (n + m + 1 - 1) =>
      z + corr) (R.map_add a l).symm

#print axioms originalFirstPerturbLiteralJetMixedAfterLower_right_leibniz31
end HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family
