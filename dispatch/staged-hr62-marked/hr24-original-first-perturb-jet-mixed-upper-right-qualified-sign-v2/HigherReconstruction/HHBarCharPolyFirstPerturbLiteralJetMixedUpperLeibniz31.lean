import HigherReconstruction.HHBarCharPolyFirstPerturbLiteralJetMixedUpper31
import HigherReconstruction.HHBarCharPolyJetMixedDifferential31
import HigherReconstruction.HHBarCharPolyJetAssoc31

/-! The upper entry with the original partial twist has the genuine mixed
right Leibniz rule. No shifted, attached or lower entry is used. -/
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

/-- The identical partial left twist acts on both incoming colors; only
the right coefficient sees the genuine mixed Hom(i,j) differential. -/
theorem originalFirstPerturbLiteralJetMixedUpper_right_leibniz31
    (M : Omission T b) (h : S ⊆ T) (W : Twist (base M h))
    (i j : Bool) (J : ℕ) (n m : ℤ)
    (x : M.literalPolyJetHomTerm31 S h j false J n)
    (c : M.literalPolyJetHomTerm31 S h i j J m) :
    originalFirstPerturbLiteralJetMixedUpper31 M h W i J (n + m)
        (M.literalPolyJetPMul31 S h i j false J rfl x c) =
      M.literalPolyJetPMul31 S h i j false J (show (n + 1) + m = n + m + 1 by omega)
        (originalFirstPerturbLiteralJetMixedUpper31 M h W j J n x) c +
      _root_.HigherReconstruction.DiagonalWeights.twist n (M.literalPolyJetPMul31 S h i j false J (show n + (m + 1) = n + m + 1 by omega)
        x ((M.literalPolyJetArrows31 S h i j J).d m c)) := by
  let w : M.literalPolyJetHomTerm31 S h false false J 1 :=
    M.literalPolyJetReduce31 S h false false J 1 ⟨W.w, W.grade⟩
  let xc := M.literalPolyJetPMul31 S h i j false J rfl x c
  let dx := (M.literalPolyJetArrows31 S h j false J).d n x
  let wx := M.literalPolyJetPMul31 S h j false false J (show 1 + n = n + 1 by omega) w x
  let R : M.literalPolyJetHomTerm31 S h j false J (n + 1) →ₗ[RelativeJetRing k J]
      M.literalPolyJetHomTerm31 S h i false J (n + m + 1) :=
    (M.literalPolyJetPMul31 S h i j false J (show (n + 1) + m = n + m + 1 by omega)).flip c
  let corr := _root_.HigherReconstruction.DiagonalWeights.twist n (M.literalPolyJetPMul31 S h i j false J
    (show n + (m + 1) = n + m + 1 by omega) x ((M.literalPolyJetArrows31 S h i j J).d m c))
  have hd : (M.literalPolyJetArrows31 S h i false J).d (n + m) xc = R dx + corr :=
    M.literalPolyJetD_pmul31 S h i j false J rfl x c
  have hw : M.literalPolyJetPMul31 S h i false false J
      (show 1 + (n + m) = n + m + 1 by omega) w xc = R wx :=
    (M.literalPolyJetPMul_assoc31 S h i j false false J
      (show 1 + n = n + 1 by omega) (show (n + 1) + m = n + m + 1 by omega) w x c).symm
  change (M.literalPolyJetArrows31 S h i false J).d (n + m) xc +
      M.literalPolyJetPMul31 S h i false false J
        (show 1 + (n + m) = n + m + 1 by omega) w xc = R (dx + wx) + corr
  calc
    _ = (R dx + corr) + R wx := congrArg₂ (· + ·) hd hw
    _ = (R dx + R wx) + corr := add_right_comm _ _ _
    _ = _ := congrArg (fun z : M.literalPolyJetHomTerm31 S h i false J (n + m + 1) =>
      z + corr) (R.map_add dx wx).symm

#print axioms originalFirstPerturbLiteralJetMixedUpper_right_leibniz31
end HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family
