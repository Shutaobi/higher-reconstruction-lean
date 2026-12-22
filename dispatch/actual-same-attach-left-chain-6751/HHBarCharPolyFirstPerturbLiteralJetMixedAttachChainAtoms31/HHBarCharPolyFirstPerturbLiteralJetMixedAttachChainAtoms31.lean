import HigherReconstruction.HHBarCharPolyFirstPerturbLiteralJetMixedAttachCoefficient31
import HigherReconstruction.HHBarCharPolyJetMixedDifferential31
import HigherReconstruction.HHBarCharPolyJetAssocRightDegree31

/-! The two sources of actual left attachment naturality are separate:
the old closed even attaching coefficient commutes with the bare d,
and the original partial twist commutes with its left action. -/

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

theorem originalFirstPerturbLiteralJetAfterAttachCoeff_leftD31
    (M : Omission T b) (h : S ⊆ T) {N : Twist (base M h)}
    (hP : Perturb (Twist.empty (base M h)) N
      (sectionP (_root_.Polynomial.X : _root_.Polynomial k) u) (sectionP 1 v))
    (i : Bool) (J : ℕ) (n q : ℤ) (e : 0 + n = q)
    (x : M.literalPolyJetHomTerm31 S h i false J n) :
    let a := originalFirstPerturbLiteralJetAfterAttachCoeff31 M h hP J
    (M.literalPolyJetArrows31 S h i false J).d q (M.literalPolyJetPMul31 S h i false false J e a x) =
      M.literalPolyJetPMul31 S h i false false J (show 0 + (n + 1) = q + 1 by omega)
        a ((M.literalPolyJetArrows31 S h i false J).d n x) := by
  intro a
  let da := (M.literalPolyJetArrows31 S h false false J).d 0 a
  let R : M.literalPolyJetHomTerm31 S h false false J ((0 : ℤ) + 1) →ₗ[RelativeJetRing k J]
      M.literalPolyJetHomTerm31 S h i false J (q + 1) :=
    (M.literalPolyJetPMul31 S h i false false J (show (0 : ℤ) + 1 + n = q + 1 by omega)).flip x
  let t := M.literalPolyJetPMul31 S h i false false J (show 0 + (n + 1) = q + 1 by omega)
    a ((M.literalPolyJetArrows31 S h i false J).d n x)
  have hda : da = 0 := originalFirstPerturbLiteralJetAfterAttachCoeff_closed31 M h hP J
  have hR : R da = 0 :=
    (congrArg (fun z : M.literalPolyJetHomTerm31 S h false false J ((0 : ℤ) + 1) =>
      R z) hda).trans R.map_zero
  calc
    _ = R da + _root_.HigherReconstruction.DiagonalWeights.twist 0 t :=
      M.literalPolyJetD_pmul31 S h i false false J e a x
    _ = 0 + t := congrArg₂ (· + ·) hR (show _root_.HigherReconstruction.DiagonalWeights.twist 0 t = t from rfl)
    _ = _ := zero_add t

theorem originalFirstPerturbLiteralJetAfterAttachCoeff_leftTwist31
    (M : Omission T b) (h : S ⊆ T) {N : Twist (base M h)}
    (hP : Perturb (Twist.empty (base M h)) N
      (sectionP (_root_.Polynomial.X : _root_.Polynomial k) u) (sectionP 1 v))
    (i : Bool) (J : ℕ) (n q : ℤ) (e : 0 + n = q)
    (x : M.literalPolyJetHomTerm31 S h i false J n) :
    let a := originalFirstPerturbLiteralJetAfterAttachCoeff31 M h hP J
    let w := M.literalPolyJetReduce31 S h false false J 1 ⟨N.w, N.grade⟩
    M.literalPolyJetPMul31 S h i false false J (show 1 + q = q + 1 by omega) w
        (M.literalPolyJetPMul31 S h i false false J e a x) =
      M.literalPolyJetPMul31 S h i false false J (show 0 + (n + 1) = q + 1 by omega) a
        (M.literalPolyJetPMul31 S h i false false J (show 1 + n = n + 1 by omega) w x) := by
  intro a w
  let ea : (1 : ℤ) + 0 = 1 := by omega
  let ew : (0 : ℤ) + 1 = 1 := by omega
  let eo : 1 + n = q + 1 := by omega
  let ex : 1 + n = n + 1 := by omega
  have hComm : M.literalPolyJetPMul31 S h false false false J ea w a =
      M.literalPolyJetPMul31 S h false false false J ew a w :=
    originalFirstPerturbLiteralJetAfterAttachCoeff_comm31 M h hP J
  calc
    _ = M.literalPolyJetPMul31 S h i false false J eo
        (M.literalPolyJetPMul31 S h false false false J ea w a) x :=
      (M.literalPolyJetPMul_assoc_rightDegree31 S h i false false false J ea eo e w a x).symm
    _ = M.literalPolyJetPMul31 S h i false false J eo
        (M.literalPolyJetPMul31 S h false false false J ew a w) x :=
      congrArg (fun z : M.literalPolyJetHomTerm31 S h false false J 1 =>
        M.literalPolyJetPMul31 S h i false false J eo z x) hComm
    _ = _ := M.literalPolyJetPMul_assoc_rightDegree31 S h i false false false J ew eo ex a w x

#print axioms originalFirstPerturbLiteralJetAfterAttachCoeff_leftD31
#print axioms originalFirstPerturbLiteralJetAfterAttachCoeff_leftTwist31
end HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family
