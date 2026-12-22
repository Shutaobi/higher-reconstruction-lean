import HigherReconstruction.HHBarCharPolyFirstPerturbLiteralJetMixedAfterD31
import HigherReconstruction.HHBarCharPolyFirstPerturbLiteralJetMixedUpperSquare31
import HigherReconstruction.HHBarCharPolyFirstPerturbLiteralJetMixedLowerSquare31
import HigherReconstruction.HHBarCharPolyFirstPerturbLiteralJetMixedAttachChain31

/-! Square zero of the exact original mixed after differential. Both
diagonal squares are the same-q derivatives, and the cross term is the
checked original shifted attaching map. -/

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

theorem originalFirstPerturbLiteralJetMixedAfterD_sq31 (M : Omission T b) (h : S ⊆ T)
    {N : Twist (base M h)}
    (hP : Perturb (Twist.empty (base M h)) N
      (sectionP (_root_.Polynomial.X : _root_.Polynomial k) u) (sectionP 1 v))
    (i : Bool) (J : ℕ) (n : ℤ) (z : originalFirstPerturbLiteralJetMixedPairTerm31 M h i J n) :
    originalFirstPerturbLiteralJetMixedAfterD31 M h hP i J (n + 1)
      (originalFirstPerturbLiteralJetMixedAfterD31 M h hP i J n z) = 0 := by
  let a := originalFirstPerturbLiteralJetMixedUpper31 M h N i J n z.1
  let c := originalFirstPerturbLiteralJetMixedAttach31 M h hP i J n z.1
  let l := originalFirstPerturbLiteralJetMixedLower31 M h N i J n z.2
  let U := originalFirstPerturbLiteralJetMixedUpper31 M h N i J (n + 1)
  let A := originalFirstPerturbLiteralJetMixedAttach31 M h hP i J (n + 1)
  let L := originalFirstPerturbLiteralJetMixedLower31 M h N i J (n + 1)
  have hU : U a = 0 := originalFirstPerturbLiteralJetMixedUpper_sq31 M h N i J n z.1
  have hL : L l = 0 := originalFirstPerturbLiteralJetMixedLower_sq31 M h N i J n z.2
  have hA : L c = -(A a) :=
    originalFirstPerturbLiteralJetMixedAttach_closed_toShift31 M h hP i J n z.1
  have hc : A a + L (c + l) = 0 := by
    calc
      _ = A a + (L c + L l) :=
        congrArg (fun y : M.literalPolyJetHomTerm31 S h i false J (n + 1 + 1 - 1) =>
          A a + y) (L.map_add c l)
      _ = A a + (-(A a) + 0) :=
        congrArg (fun y : M.literalPolyJetHomTerm31 S h i false J (n + 1 + 1 - 1) =>
          A a + y) (congrArg₂ (· + ·) hA hL)
      _ = _ := by rw [add_zero, add_neg_cancel]
  have hD : originalFirstPerturbLiteralJetMixedAfterD31 M h hP i J n z = (a, c + l) :=
    originalFirstPerturbLiteralJetMixedAfterD_apply31 M h hP i J n z
  calc
    _ = originalFirstPerturbLiteralJetMixedAfterD31 M h hP i J (n + 1) (a, c + l) :=
      congrArg (fun y : originalFirstPerturbLiteralJetMixedPairTerm31 M h i J (n + 1) =>
        originalFirstPerturbLiteralJetMixedAfterD31 M h hP i J (n + 1) y) hD
    _ = (U a, A a + L (c + l)) :=
      originalFirstPerturbLiteralJetMixedAfterD_apply31 M h hP i J (n + 1) (a, c + l)
    _ = _ := Prod.ext hU hc

#print axioms originalFirstPerturbLiteralJetMixedAfterD_sq31
end HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family
