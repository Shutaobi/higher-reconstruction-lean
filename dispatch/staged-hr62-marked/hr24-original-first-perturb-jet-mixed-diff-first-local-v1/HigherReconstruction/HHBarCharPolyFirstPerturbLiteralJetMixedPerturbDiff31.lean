import HigherReconstruction.HHBarCharPolyFirstPerturbLiteralJetPerturbCoeffFactor31
import HigherReconstruction.HHBarCharPolyFirstPerturbLiteralJetMixedUpper31
import HigherReconstruction.HHBarCharPolyJetAssocRightDegree31

/-! The first local mixed identity from the actual original hP.diff.
The empty before upper entry is the bare d of this incoming Hom, not
the false,false differential substituted for a different input. -/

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

theorem originalFirstPerturbLiteralJetMixedUpper_perturb_diff31
    (M : Omission T b) (h : S ⊆ T) {N : Twist (base M h)}
    (hP : Perturb (Twist.empty (base M h)) N
      (sectionP (_root_.Polynomial.X : _root_.Polynomial k) u) (sectionP 1 v))
    (i : Bool) (J : ℕ) (n : ℤ) (x : M.literalPolyJetHomTerm31 S h i false J n) :
    originalFirstPerturbLiteralJetMixedUpper31 M h N i J n x =
      (M.literalPolyJetArrows31 S h i false J).d n x +
        M.literalPolyJetPMul31 S h i false false J (show 1 + (n + 1 - 1) = n + 1 by omega)
          (originalFirstPerturbLiteralJetPositiveShearCoeff31 M h hP J)
          (originalFirstPerturbLiteralJetMixedAttach31 M h hP i J n x) := by
  let a := originalFirstPerturbLiteralJetPositiveShearCoeff31 M h hP J
  let v := originalFirstPerturbLiteralJetAfterAttachCoeff31 M h hP J
  let w := originalFirstPerturbLiteralJetTwistCoeff31 M h N J
  let e₀ : (1 : ℤ) + 0 = 1 := by omega
  let e₁ : 1 + n = n + 1 := by omega
  let eV : 0 + n = n + 1 - 1 := by omega
  let e₂ : 1 + (n + 1 - 1) = n + 1 := by omega
  have hw : w = M.literalPolyJetPMul31 S h false false false J e₀ a v :=
    originalFirstPerturbLiteralJetTwistCoeff_factor31 M h hP J
  have hV : originalFirstPerturbLiteralJetMixedAttach31 M h hP i J n x =
      M.literalPolyJetPMul31 S h i false false J eV v x :=
    originalFirstPerturbLiteralJetMixedAttach_coeff_read31 M h hP i J n x
  have hp :
      M.literalPolyJetPMul31 S h i false false J e₁ w x =
        M.literalPolyJetPMul31 S h i false false J e₂ a
          (originalFirstPerturbLiteralJetMixedAttach31 M h hP i J n x) := by
    calc
      _ = M.literalPolyJetPMul31 S h i false false J e₁
          (M.literalPolyJetPMul31 S h false false false J e₀ a v) x :=
        congrArg (fun y : M.literalPolyJetHomTerm31 S h false false J 1 =>
          M.literalPolyJetPMul31 S h i false false J e₁ y x) hw
      _ = M.literalPolyJetPMul31 S h i false false J e₂ a
          (M.literalPolyJetPMul31 S h i false false J eV v x) :=
        M.literalPolyJetPMul_assoc_rightDegree31 S h i false false false J e₀ e₁ eV a v x
      _ = _ := congrArg (fun y : M.literalPolyJetHomTerm31 S h i false J (n + 1 - 1) =>
        M.literalPolyJetPMul31 S h i false false J e₂ a y) hV.symm
  change (M.literalPolyJetArrows31 S h i false J).d n x +
    M.literalPolyJetPMul31 S h i false false J e₁ w x = _
  exact congrArg (fun y : M.literalPolyJetHomTerm31 S h i false J (n + 1) =>
    (M.literalPolyJetArrows31 S h i false J).d n x + y) hp

#print axioms originalFirstPerturbLiteralJetMixedUpper_perturb_diff31
end HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family
