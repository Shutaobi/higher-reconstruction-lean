import HigherReconstruction.HHBarCharPolyFirstPerturbLiteralJetMixedCurvature31
import HigherReconstruction.HHBarCharPolyFirstPerturbLiteralJetMixedUpper31
import HigherReconstruction.HHBarCharPolyJetMixedDifferential31
import HigherReconstruction.HHBarCharPolyJetAssocRightDegree31

/-! On either incoming original color, the true upper square is left
multiplication by the literal same-q curvature. No attaching entry is used. -/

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

theorem originalFirstPerturbLiteralJetMixedUpper_sq_curvature31
    (M : Omission T b) (h : S ⊆ T) (W : Twist (base M h))
    (i : Bool) (J : ℕ) (n : ℤ) (x : M.literalPolyJetHomTerm31 S h i false J n) :
    let a := originalFirstPerturbLiteralJetTwistCoeff31 M h W J
    originalFirstPerturbLiteralJetMixedUpper31 M h W i J (n + 1)
        (originalFirstPerturbLiteralJetMixedUpper31 M h W i J n x) =
      M.literalPolyJetPMul31 S h i false false J (show (1 : ℤ) + 1 + n = n + 1 + 1 by omega)
        ((M.literalPolyJetArrows31 S h false false J).d 1 a +
          M.literalPolyJetPMul31 S h false false false J (rfl : (1 : ℤ) + 1 = 1 + 1) a a) x := by
  intro a
  let C := M.literalPolyJetArrows31 S h i false J
  let da := (M.literalPolyJetArrows31 S h false false J).d 1 a
  let aa := M.literalPolyJetPMul31 S h false false false J (rfl : (1 : ℤ) + 1 = 1 + 1) a a
  let e : 1 + n = n + 1 := by omega
  let e₂ : (1 : ℤ) + 1 + n = n + 1 + 1 := by omega
  let dx := C.d n x
  let ax := M.literalPolyJetPMul31 S h i false false J e a x
  let F : M.literalPolyJetHomTerm31 S h i false J (n + 1) →ₗ[RelativeJetRing k J]
      M.literalPolyJetHomTerm31 S h i false J (n + 1 + 1) :=
    M.literalPolyJetPMul31 S h i false false J (show 1 + (n + 1) = n + 1 + 1 by omega) a
  let R : M.literalPolyJetHomTerm31 S h false false J ((1 : ℤ) + 1) →ₗ[RelativeJetRing k J]
      M.literalPolyJetHomTerm31 S h i false J (n + 1 + 1) :=
    (M.literalPolyJetPMul31 S h i false false J e₂).flip x
  have hdA : C.d (n + 1) ax = R da + -(F dx) := by
    calc
      _ = R da + _root_.HigherReconstruction.DiagonalWeights.twist 1 (F dx) :=
        M.literalPolyJetD_pmul31 S h i false false J e a x
      _ = _ := rfl
  have hd : C.d (n + 1) (dx + ax) = R da + -(F dx) := by
    calc
      _ = C.d (n + 1) dx + C.d (n + 1) ax := (C.d (n + 1)).map_add dx ax
      _ = 0 + (R da + -(F dx)) := congrArg₂ (· + ·) (C.dd n x) hdA
      _ = _ := zero_add _
  have ha : F ax = R aa :=
    (M.literalPolyJetPMul_assoc_rightDegree31 S h i false false false J
      (rfl : (1 : ℤ) + 1 = 1 + 1) e₂ e a a x).symm
  have hc : -(F dx) + (F dx + F ax) = F ax := by
    rw [← add_assoc, neg_add_cancel, zero_add]
  change C.d (n + 1) (dx + ax) + F (dx + ax) = R (da + aa)
  calc
    _ = (R da + -(F dx)) + (F dx + F ax) := congrArg₂ (· + ·) hd (F.map_add dx ax)
    _ = R da + (-(F dx) + (F dx + F ax)) := add_assoc _ _ _
    _ = R da + F ax := congrArg (fun z : M.literalPolyJetHomTerm31 S h i false J (n + 1 + 1) =>
      R da + z) hc
    _ = R da + R aa := congrArg (fun z : M.literalPolyJetHomTerm31 S h i false J (n + 1 + 1) =>
      R da + z) ha
    _ = _ := (R.map_add da aa).symm

theorem originalFirstPerturbLiteralJetMixedUpper_sq31
    (M : Omission T b) (h : S ⊆ T) (W : Twist (base M h))
    (i : Bool) (J : ℕ) (n : ℤ) (x : M.literalPolyJetHomTerm31 S h i false J n) :
    originalFirstPerturbLiteralJetMixedUpper31 M h W i J (n + 1)
      (originalFirstPerturbLiteralJetMixedUpper31 M h W i J n x) = 0 := by
  let a := originalFirstPerturbLiteralJetTwistCoeff31 M h W J
  let da := (M.literalPolyJetArrows31 S h false false J).d 1 a
  let aa := M.literalPolyJetPMul31 S h false false false J (rfl : (1 : ℤ) + 1 = 1 + 1) a a
  let R : M.literalPolyJetHomTerm31 S h false false J ((1 : ℤ) + 1) →ₗ[RelativeJetRing k J]
      M.literalPolyJetHomTerm31 S h i false J (n + 1 + 1) :=
    (M.literalPolyJetPMul31 S h i false false J (show (1 : ℤ) + 1 + n = n + 1 + 1 by omega)).flip x
  have hm : da + aa = 0 := originalFirstPerturbLiteralJetTwistCoeff_mc31 M h W J
  calc
    _ = R (da + aa) := originalFirstPerturbLiteralJetMixedUpper_sq_curvature31 M h W i J n x
    _ = R 0 := congrArg (fun z : M.literalPolyJetHomTerm31 S h false false J ((1 : ℤ) + 1) =>
      R z) hm
    _ = _ := R.map_zero

#print axioms originalFirstPerturbLiteralJetMixedUpper_sq_curvature31
#print axioms originalFirstPerturbLiteralJetMixedUpper_sq31
end HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family
