import HigherReconstruction.HHBarCharPolyFirstPerturbLiteralJetMixedShear31
import HigherReconstruction.HHBarCharPolyFirstPerturbLiteralJetMixedRightInputRegrade31
import HigherReconstruction.HHBarCharPolyFirstPerturbLiteralJetMixedPerturbCancel31
import HigherReconstruction.HHBarCharPolyFirstPerturbLiteralJetMixedLowerReadAndTransfer31

/-! The upper shear incidence uses the actual negative coefficient on
both sides. Cancellation before the shift and transport of the second
argument identify its value on the actual lower entry. -/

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

theorem originalFirstPerturbLiteralJetMixedShearCoeff_left_neg31
    (M : Omission T b) (h : S ⊆ T) {N : Twist (base M h)}
    (hP : Perturb (Twist.empty (base M h)) N
      (sectionP (_root_.Polynomial.X : _root_.Polynomial k) u) (sectionP 1 v))
    (i : Bool) (J : ℕ) (p t : ℤ) (e : 1 + p = t)
    (x : M.literalPolyJetHomTerm31 S h i false J p) :
    M.literalPolyJetPMul31 S h i false false J e
        (originalFirstPerturbLiteralJetMixedShearCoeff31 M h hP J) x =
      -(M.literalPolyJetPMul31 S h i false false J e
        (originalFirstPerturbLiteralJetPositiveShearCoeff31 M h hP J) x) := by
  let a := originalFirstPerturbLiteralJetPositiveShearCoeff31 M h hP J
  let b := originalFirstPerturbLiteralJetMixedShearCoeff31 M h hP J
  let R : M.literalPolyJetHomTerm31 S h false false J 1 →ₗ[RelativeJetRing k J]
      M.literalPolyJetHomTerm31 S h i false J t :=
    (M.literalPolyJetPMul31 S h i false false J e).flip x
  have hb : b = -a := originalFirstPerturbLiteralJetNegativeShearRep_eq31 M h hP J
  exact (congrArg (fun z : M.literalPolyJetHomTerm31 S h false false J 1 =>
    R z) hb).trans (R.map_neg a)

theorem originalFirstPerturbLiteralJetMixedShear_upper_incidence31
    (M : Omission T b) (h : S ⊆ T) {N : Twist (base M h)}
    (hP : Perturb (Twist.empty (base M h)) N
      (sectionP (_root_.Polynomial.X : _root_.Polynomial k) u) (sectionP 1 v))
    (i : Bool) (J : ℕ) (n : ℤ)
    (y : M.literalPolyJetHomTerm31 S h i false J (n - 1)) :
    (M.literalPolyJetArrows31 S h i false J).d n
        (M.literalPolyJetPMul31 S h i false false J (show 1 + (n - 1) = n by omega)
          (originalFirstPerturbLiteralJetMixedShearCoeff31 M h hP J) y) =
      M.literalPolyJetPMul31 S h i false false J (show 1 + (n + 1 - 1) = n + 1 by omega)
        (originalFirstPerturbLiteralJetMixedShearCoeff31 M h hP J)
        (originalFirstPerturbLiteralJetMixedLower31 M h N i J n y) := by
  let a := originalFirstPerturbLiteralJetPositiveShearCoeff31 M h hP J
  let b := originalFirstPerturbLiteralJetMixedShearCoeff31 M h hP J
  let u := originalFirstPerturbLiteralJetMixedUpper31 M h N i J (n - 1) y
  let e₀ : 1 + (n - 1) = n := by omega
  let eP : 1 + (n - 1 + 1) = n + 1 := by omega
  let eL : 1 + (n + 1 - 1) = n + 1 := by omega
  let eR : n - 1 + 1 = n + 1 - 1 := by omega
  let s₀ := M.literalPolyJetPMul31 S h i false false J e₀ a y
  let d := (M.literalPolyJetArrows31 S h i false J).d n
  let Q : M.literalPolyJetHomTerm31 S h i false J (n - 1 + 1) →ₗ[RelativeJetRing k J]
      M.literalPolyJetHomTerm31 S h i false J (n + 1) :=
    M.literalPolyJetPMul31 S h i false false J eP a
  let F : M.literalPolyJetHomTerm31 S h i false J (n + 1 - 1) →ₗ[RelativeJetRing k J]
      M.literalPolyJetHomTerm31 S h i false J (n + 1) :=
    M.literalPolyJetPMul31 S h i false false J eL b
  let g := originalFirstPerturbLiteralJetMixedRegrade31 M h i J eR
  have hCancel : d s₀ = -(Q u) :=
    originalFirstPerturbLiteralJetMixedUpper_perturb_cancel31 M h hP i J (n - 1) n e₀ y
  have hD : d (M.literalPolyJetPMul31 S h i false false J e₀ b y) = Q u := by
    calc
      _ = d (-s₀) :=
        congrArg (fun x : M.literalPolyJetHomTerm31 S h i false J n => d x)
          (originalFirstPerturbLiteralJetMixedShearCoeff_left_neg31 M h hP i J (n - 1) n e₀ y)
      _ = -(d s₀) := d.map_neg s₀
      _ = -(-(Q u)) := congrArg Neg.neg hCancel
      _ = _ := neg_neg _
  have hL : originalFirstPerturbLiteralJetMixedLower31 M h N i J n y = g (-u) :=
    originalFirstPerturbLiteralJetMixedLower_neg_regrade_apply31 M h N i J n eR y
  have hRight : F (originalFirstPerturbLiteralJetMixedLower31 M h N i J n y) = Q u := by
    calc
      _ = F (g (-u)) :=
        congrArg (fun z : M.literalPolyJetHomTerm31 S h i false J (n + 1 - 1) => F z) hL
      _ = M.literalPolyJetPMul31 S h i false false J eP b (-u) :=
        (originalFirstPerturbLiteralJetMixedRegrade_pmul_rightInput31 M h i J eR eP eL b (-u)).symm
      _ = -(Q (-u)) :=
        originalFirstPerturbLiteralJetMixedShearCoeff_left_neg31 M h hP i J (n - 1 + 1) (n + 1) eP (-u)
      _ = -(-(Q u)) := congrArg Neg.neg (Q.map_neg u)
      _ = _ := neg_neg _
  exact hD.trans hRight.symm

#print axioms originalFirstPerturbLiteralJetMixedShearCoeff_left_neg31
#print axioms originalFirstPerturbLiteralJetMixedShear_upper_incidence31
end HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family
