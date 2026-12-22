import HigherReconstruction.HHBarCharPolyFirstPerturbLiteralJetMixedUpper31
import HigherReconstruction.HHBarCharPolyJetMixedDifferential31
import HigherReconstruction.HHBarCharPolyJetAssocRightDegree31

/-! Before the lower regrade, the true shifted input may already have
been placed in a selected degree by equality. Use actual d and associativity
on exactly that degree; no unshifted Leibniz declaration is needed. -/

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

theorem originalFirstPerturbLiteralJetMixedShiftedInput_leibniz31
    (M : Omission T b) (h : S ⊆ T) (W : Twist (base M h))
    (i j : Bool) (J : ℕ) (p m q : ℤ) (e : p + m = q)
    (x : M.literalPolyJetHomTerm31 S h j false J p)
    (c : M.literalPolyJetHomTerm31 S h i j J m) :
    originalFirstPerturbLiteralJetMixedUpper31 M h W i J q
        (M.literalPolyJetPMul31 S h i j false J e x c) =
      M.literalPolyJetPMul31 S h i j false J (show p + 1 + m = q + 1 by omega)
        (originalFirstPerturbLiteralJetMixedUpper31 M h W j J p x) c +
      _root_.HigherReconstruction.DiagonalWeights.twist p
        (M.literalPolyJetPMul31 S h i j false J (show p + (m + 1) = q + 1 by omega)
          x ((M.literalPolyJetArrows31 S h i j J).d m c)) := by
  let w : M.literalPolyJetHomTerm31 S h false false J 1 :=
    M.literalPolyJetReduce31 S h false false J 1 ⟨W.w, W.grade⟩
  let eW : 1 + p = p + 1 := by omega
  let eP : p + 1 + m = q + 1 := by omega
  let xc := M.literalPolyJetPMul31 S h i j false J e x c
  let dx := (M.literalPolyJetArrows31 S h j false J).d p x
  let wx := M.literalPolyJetPMul31 S h j false false J eW w x
  let R : M.literalPolyJetHomTerm31 S h j false J (p + 1) →ₗ[RelativeJetRing k J]
      M.literalPolyJetHomTerm31 S h i false J (q + 1) :=
    (M.literalPolyJetPMul31 S h i j false J eP).flip c
  let corr := _root_.HigherReconstruction.DiagonalWeights.twist p
    (M.literalPolyJetPMul31 S h i j false J (show p + (m + 1) = q + 1 by omega)
      x ((M.literalPolyJetArrows31 S h i j J).d m c))
  have hd : (M.literalPolyJetArrows31 S h i false J).d q xc = R dx + corr :=
    M.literalPolyJetD_pmul31 S h i j false J e x c
  have hw : M.literalPolyJetPMul31 S h i false false J
      (show 1 + q = q + 1 by omega) w xc = R wx :=
    (M.literalPolyJetPMul_assoc_rightDegree31 S h i j false false J eW eP e w x c).symm
  change (M.literalPolyJetArrows31 S h i false J).d q xc +
    M.literalPolyJetPMul31 S h i false false J
      (show 1 + q = q + 1 by omega) w xc = R (dx + wx) + corr
  calc
    _ = (R dx + corr) + R wx := congrArg₂ (· + ·) hd hw
    _ = (R dx + R wx) + corr := add_right_comm _ _ _
    _ = _ := congrArg (fun z : M.literalPolyJetHomTerm31 S h i false J (q + 1) =>
      z + corr) (R.map_add dx wx).symm

#print axioms originalFirstPerturbLiteralJetMixedShiftedInput_leibniz31
end HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family
