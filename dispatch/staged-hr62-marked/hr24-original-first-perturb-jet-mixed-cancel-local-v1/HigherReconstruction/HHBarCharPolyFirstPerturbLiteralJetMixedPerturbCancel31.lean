import HigherReconstruction.HHBarCharPolyFirstPerturbLiteralJetPerturbCancelAtoms31
import HigherReconstruction.HHBarCharPolyFirstPerturbLiteralJetPerturbCoeffFactor31
import HigherReconstruction.HHBarCharPolyFirstPerturbLiteralJetMixedUpper31
import HigherReconstruction.HHBarCharPolyJetAssocRightDegree31

/-! The original first hP.cancel on the actual mixed jet Hom: the left
degree-one coefficient kills the extra after twist and has the original
negative incidence with the before differential. No mixed hP.diff or
graded shear definition is used. -/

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

theorem originalFirstPerturbLiteralJetPositiveShearCoeff_annihilateTwist31
    (M : Omission T b) (h : S ⊆ T) {N : Twist (base M h)}
    (hP : Perturb (Twist.empty (base M h)) N
      (sectionP (_root_.Polynomial.X : _root_.Polynomial k) u) (sectionP 1 v))
    (J : ℕ) :
    M.literalPolyJetPMul31 S h false false false J (rfl : (1 : ℤ) + 1 = 1 + 1)
      (originalFirstPerturbLiteralJetPositiveShearCoeff31 M h hP J)
      (originalFirstPerturbLiteralJetTwistCoeff31 M h N J) = 0 := by
  let a := originalFirstPerturbLiteralJetPositiveShearCoeff31 M h hP J
  let v := originalFirstPerturbLiteralJetAfterAttachCoeff31 M h hP J
  let w := originalFirstPerturbLiteralJetTwistCoeff31 M h N J
  let e₀ : (1 : ℤ) + 0 = 1 := by omega
  let e₁ : (1 : ℤ) + 1 = 1 + 1 := rfl
  let eV : (1 : ℤ) + 1 + 0 = 1 + 1 := by omega
  let A := M.literalPolyJetPMul31 S h false false false J e₁ a a
  let R := (M.literalPolyJetPMul31 S h false false false J eV).flip v
  have hW : w = M.literalPolyJetPMul31 S h false false false J e₀ a v :=
    originalFirstPerturbLiteralJetTwistCoeff_factor31 M h hP J
  have hZero : A = 0 := originalFirstPerturbLiteralJetPositiveShearRep_square31 M h hP J
  calc
    _ = M.literalPolyJetPMul31 S h false false false J e₁ a
        (M.literalPolyJetPMul31 S h false false false J e₀ a v) :=
      congrArg (fun z : M.literalPolyJetHomTerm31 S h false false J 1 =>
        M.literalPolyJetPMul31 S h false false false J e₁ a z) hW
    _ = R A :=
      (M.literalPolyJetPMul_assoc_rightDegree31 S h false false false false J e₁ eV e₀ a a v).symm
    _ = R 0 := congrArg (fun z : M.literalPolyJetHomTerm31 S h false false J ((1 : ℤ) + 1) =>
      R z) hZero
    _ = _ := R.map_zero

theorem originalFirstPerturbLiteralJetMixedUpper_perturb_cancel31
    (M : Omission T b) (h : S ⊆ T) {N : Twist (base M h)}
    (hP : Perturb (Twist.empty (base M h)) N
      (sectionP (_root_.Polynomial.X : _root_.Polynomial k) u) (sectionP 1 v))
    (i : Bool) (J : ℕ) (p t : ℤ) (e : 1 + p = t)
    (x : M.literalPolyJetHomTerm31 S h i false J p) :
    let a := originalFirstPerturbLiteralJetPositiveShearCoeff31 M h hP J
    (M.literalPolyJetArrows31 S h i false J).d t (M.literalPolyJetPMul31 S h i false false J e a x) =
      -(M.literalPolyJetPMul31 S h i false false J (show 1 + (p + 1) = t + 1 by omega)
        a (originalFirstPerturbLiteralJetMixedUpper31 M h N i J p x)) := by
  intro a
  let w := originalFirstPerturbLiteralJetTwistCoeff31 M h N J
  let dx := (M.literalPolyJetArrows31 S h i false J).d p x
  let eW : 1 + p = p + 1 := by omega
  let eF : 1 + (p + 1) = t + 1 := by omega
  let eR : (1 : ℤ) + 1 + p = t + 1 := by omega
  let wx := M.literalPolyJetPMul31 S h i false false J eW w x
  let aw := M.literalPolyJetPMul31 S h false false false J (rfl : (1 : ℤ) + 1 = 1 + 1) a w
  let F : M.literalPolyJetHomTerm31 S h i false J (p + 1) →ₗ[RelativeJetRing k J]
      M.literalPolyJetHomTerm31 S h i false J (t + 1) :=
    M.literalPolyJetPMul31 S h i false false J eF a
  let R : M.literalPolyJetHomTerm31 S h false false J ((1 : ℤ) + 1) →ₗ[RelativeJetRing k J]
      M.literalPolyJetHomTerm31 S h i false J (t + 1) :=
    (M.literalPolyJetPMul31 S h i false false J eR).flip x
  have hAW : aw = 0 := originalFirstPerturbLiteralJetPositiveShearCoeff_annihilateTwist31 M h hP J
  have hF : F wx = 0 := by
    calc
      _ = R aw := (M.literalPolyJetPMul_assoc_rightDegree31 S h i false false false J
        (rfl : (1 : ℤ) + 1 = 1 + 1) eR eW a w x).symm
      _ = R 0 := congrArg (fun z : M.literalPolyJetHomTerm31 S h false false J ((1 : ℤ) + 1) =>
        R z) hAW
      _ = _ := R.map_zero
  have hU : F (originalFirstPerturbLiteralJetMixedUpper31 M h N i J p x) = F dx := by
    change F (dx + wx) = F dx
    calc
      _ = F dx + F wx := F.map_add dx wx
      _ = F dx + 0 := congrArg (fun z : M.literalPolyJetHomTerm31 S h i false J (t + 1) =>
        F dx + z) hF
      _ = _ := add_zero _
  calc
    _ = -(F dx) := originalFirstPerturbLiteralJetPositiveShearRep_bare_cancel31 M h hP i J p t e x
    _ = _ := congrArg Neg.neg hU.symm

#print axioms originalFirstPerturbLiteralJetPositiveShearCoeff_annihilateTwist31
#print axioms originalFirstPerturbLiteralJetMixedUpper_perturb_cancel31
end HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family
