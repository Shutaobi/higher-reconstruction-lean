import HigherReconstruction.HHBarCharPolyFirstPerturbLiteralJetMixedShiftedInput31
import HigherReconstruction.HHBarCharPolyFirstPerturbLiteralJetMixedLowerReadAndTransfer31

/-! Assemble only the original mixed negative shift. Its pre-regrade
input uses the selected right-inner degree rather than definitional
equality of two different integer expressions. -/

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

theorem originalFirstPerturbLiteralJetMixedLower_right_leibniz31
    (M : Omission T b) (h : S ⊆ T) (W : Twist (base M h))
    (i j : Bool) (J : ℕ) (n m : ℤ)
    (y : M.literalPolyJetHomTerm31 S h j false J (n - 1))
    (c : M.literalPolyJetHomTerm31 S h i j J m) :
    originalFirstPerturbLiteralJetMixedLower31 M h W i J (n + m)
      (M.literalPolyJetPMul31 S h i j false J (show (n - 1) + m = n + m - 1 by omega) y c) =
    M.literalPolyJetPMul31 S h i j false J
      (show (n + 1 - 1) + m = n + m + 1 - 1 by omega)
      (originalFirstPerturbLiteralJetMixedLower31 M h W j J n y) c +
    _root_.HigherReconstruction.DiagonalWeights.twist n
      (M.literalPolyJetPMul31 S h i j false J
        (show (n - 1) + (m + 1) = n + m + 1 - 1 by omega)
        y ((M.literalPolyJetArrows31 S h i j J).d m c)) := by
  let eY : (n - 1) + m = n + m - 1 := by omega
  let eI : n + m - 1 + 1 = n + m + 1 - 1 := by omega
  let eJ : n - 1 + 1 = n + 1 - 1 := by omega
  let eP : (n - 1 + 1) + m = n + m - 1 + 1 := by omega
  let eP' : (n + 1 - 1) + m = n + m + 1 - 1 := by omega
  let eC : (n - 1) + (m + 1) = n + m - 1 + 1 := by omega
  let eC' : (n - 1) + (m + 1) = n + m + 1 - 1 := by omega
  let yC := M.literalPolyJetPMul31 S h i j false J eY y c
  let u := originalFirstPerturbLiteralJetMixedUpper31 M h W j J (n - 1) y
  let dc := (M.literalPolyJetArrows31 S h i j J).d m c
  let g := originalFirstPerturbLiteralJetMixedRegrade31 M h i J eI
  let r := originalFirstPerturbLiteralJetMixedRegrade31 M h j J eJ
  have hD :
      originalFirstPerturbLiteralJetMixedUpper31 M h W i J (n + m - 1) yC =
        M.literalPolyJetPMul31 S h i j false J eP u c +
          _root_.HigherReconstruction.DiagonalWeights.twist (n - 1)
            (M.literalPolyJetPMul31 S h i j false J eC y dc) :=
    originalFirstPerturbLiteralJetMixedShiftedInput_leibniz31 M h W i j J (n - 1) m
      (n + m - 1) eY y c
  have hy : originalFirstPerturbLiteralJetMixedLower31 M h W j J n y = r (-u) :=
    originalFirstPerturbLiteralJetMixedLower_neg_regrade_apply31 M h W j J n eJ y
  calc
    _ = g (-(originalFirstPerturbLiteralJetMixedUpper31 M h W i J (n + m - 1) yC)) :=
      originalFirstPerturbLiteralJetMixedLower_neg_regrade_apply31 M h W i J (n + m) eI yC
    _ = g (-(M.literalPolyJetPMul31 S h i j false J eP u c +
        _root_.HigherReconstruction.DiagonalWeights.twist (n - 1)
          (M.literalPolyJetPMul31 S h i j false J eC y dc))) :=
      congrArg (fun z : M.literalPolyJetHomTerm31 S h i false J (n + m - 1 + 1) => g (-z)) hD
    _ = M.literalPolyJetPMul31 S h i j false J eP' (r (-u)) c +
        _root_.HigherReconstruction.DiagonalWeights.twist n
          (M.literalPolyJetPMul31 S h i j false J eC' y dc) :=
      originalFirstPerturbLiteralJetMixedRegrade_neg_pmul_sum31 M h i j J
        eJ eI eP eP' eC eC' n u c y dc
    _ = _ := congrArg (fun z : M.literalPolyJetHomTerm31 S h j false J (n + 1 - 1) =>
      M.literalPolyJetPMul31 S h i j false J eP' z c +
        _root_.HigherReconstruction.DiagonalWeights.twist n
          (M.literalPolyJetPMul31 S h i j false J eC' y dc)) hy.symm

#print axioms originalFirstPerturbLiteralJetMixedLower_right_leibniz31
end HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family
