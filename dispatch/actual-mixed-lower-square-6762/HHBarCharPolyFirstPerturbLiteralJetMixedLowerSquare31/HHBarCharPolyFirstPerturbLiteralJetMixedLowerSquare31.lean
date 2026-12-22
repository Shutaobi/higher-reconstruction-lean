import HigherReconstruction.HHBarCharPolyFirstPerturbLiteralJetMixedUpperSquare31
import HigherReconstruction.HHBarCharPolyFirstPerturbLiteralJetMixedLowerSquareTransfer31

/-! The original negative shifted square vanishes in either Bool incoming
color by the same-q upper curvature. No mixed attaching square is inferred. -/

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

theorem originalFirstPerturbLiteralJetMixedLower_sq31
    (M : Omission T b) (h : S ⊆ T) (W : Twist (base M h))
    (i : Bool) (J : ℕ) (n : ℤ) (x : M.literalPolyJetHomTerm31 S h i false J (n - 1)) :
    originalFirstPerturbLiteralJetMixedLower31 M h W i J (n + 1)
      (originalFirstPerturbLiteralJetMixedLower31 M h W i J n x) = 0 := by
  let e : n - 1 + 1 + 1 = n + 1 - 1 + 1 := by omega
  let e' : n + 1 - 1 + 1 = n + 1 + 1 - 1 := by omega
  let g := originalFirstPerturbLiteralJetMixedRegrade31 M h i J e
  let g' := originalFirstPerturbLiteralJetMixedRegrade31 M h i J e'
  let b := originalFirstPerturbLiteralJetMixedUpper31 M h W i J (n - 1 + 1)
    (originalFirstPerturbLiteralJetMixedUpper31 M h W i J (n - 1) x)
  have hb : b = 0 := originalFirstPerturbLiteralJetMixedUpper_sq31 M h W i J (n - 1) x
  calc
    _ = g' (g b) := originalFirstPerturbLiteralJetMixedLower_sq_regrade31 M h W i J n x
    _ = g' (g 0) :=
      congrArg (fun z : M.literalPolyJetHomTerm31 S h i false J (n - 1 + 1 + 1) =>
        g' (g z)) hb
    _ = g' 0 := congrArg (fun z : M.literalPolyJetHomTerm31 S h i false J (n + 1 - 1 + 1) =>
      g' z) g.map_zero
    _ = _ := g'.map_zero

#print axioms originalFirstPerturbLiteralJetMixedLower_sq31
end HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family
