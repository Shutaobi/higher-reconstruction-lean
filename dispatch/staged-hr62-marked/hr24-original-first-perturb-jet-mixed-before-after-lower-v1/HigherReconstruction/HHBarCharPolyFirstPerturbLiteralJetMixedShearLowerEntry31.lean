import HigherReconstruction.HHBarCharPolyFirstPerturbLiteralJetPerturbEvenOddSwap31
import HigherReconstruction.HHBarCharPolyFirstPerturbLiteralJetMixedLowerBeforeDelta31
import HigherReconstruction.HHBarCharPolyJetAssocRightDegree31

/-! The exact lower row of the original mixed shear chain identity. This
uses the original even/odd coefficient exchange, and the lower difference
in its actual shifted degree. No upper diff or cancel proof is needed. -/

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

open HigherReconstruction.Characteristic.Envelope.Twist (Perturb)

variable {u v : End k I}

theorem originalFirstPerturbLiteralJetMixedAttach_positiveShear31
    (M : Omission T b) (h : S ⊆ T) {N : Twist (base M h)}
    (hP : Perturb (Twist.empty (base M h)) N
      (sectionP (_root_.Polynomial.X : _root_.Polynomial k) u) (sectionP 1 v))
    (i : Bool) (J : ℕ) (n : ℤ) (y : M.literalPolyJetHomTerm31 S h i false J (n - 1)) :
    originalFirstPerturbLiteralJetMixedAttach31 M h hP i J n
      (M.literalPolyJetPMul31 S h i false false J (show 1 + (n - 1) = n by omega)
        (originalFirstPerturbLiteralJetPositiveShearCoeff31 M h hP J) y) =
      M.literalPolyJetPMul31 S h i false false J (show 1 + (n - 1) = n + 1 - 1 by omega)
        (originalFirstPerturbLiteralJetTwistCoeff31 M h N J) y := by
  let a := originalFirstPerturbLiteralJetPositiveShearCoeff31 M h hP J
  let v₀ := originalFirstPerturbLiteralJetAfterAttachCoeff31 M h hP J
  let w := originalFirstPerturbLiteralJetTwistCoeff31 M h N J
  let es : 1 + (n - 1) = n := by omega
  let eV : 0 + n = n + 1 - 1 := by omega
  let eVA : (0 : ℤ) + 1 = 1 := by omega
  let eAV : (1 : ℤ) + 0 = 1 := by omega
  let ew : 1 + (n - 1) = n + 1 - 1 := by omega
  let s := M.literalPolyJetPMul31 S h i false false J es a y
  have hc : M.literalPolyJetPMul31 S h false false false J eVA v₀ a =
      M.literalPolyJetPMul31 S h false false false J eAV a v₀ :=
    originalFirstPerturbLiteralJetAttach_shear_coeff_comm31 M h hP J
  have hw : w = M.literalPolyJetPMul31 S h false false false J eAV a v₀ :=
    originalFirstPerturbLiteralJetTwistCoeff_factor31 M h hP J
  calc
    _ = M.literalPolyJetPMul31 S h i false false J eV v₀ s :=
      originalFirstPerturbLiteralJetMixedAttach_coeff_read31 M h hP i J n s
    _ = M.literalPolyJetPMul31 S h i false false J ew
        (M.literalPolyJetPMul31 S h false false false J eVA v₀ a) y :=
      (M.literalPolyJetPMul_assoc_rightDegree31 S h i false false false J eVA ew es v₀ a y).symm
    _ = M.literalPolyJetPMul31 S h i false false J ew w y :=
      congrArg (fun z : M.literalPolyJetHomTerm31 S h false false J 1 =>
        M.literalPolyJetPMul31 S h i false false J ew z y) (hc.trans hw.symm)

theorem originalFirstPerturbLiteralJetMixedShear_lower_row31
    (M : Omission T b) (h : S ⊆ T) {N : Twist (base M h)}
    (hP : Perturb (Twist.empty (base M h)) N
      (sectionP (_root_.Polynomial.X : _root_.Polynomial k) u) (sectionP 1 v))
    (i : Bool) (J : ℕ) (n : ℤ)
    (x : M.literalPolyJetHomTerm31 S h i false J n)
    (y : M.literalPolyJetHomTerm31 S h i false J (n - 1)) :
    let negA := M.literalPolyJetReduce31 S h false false J 1
      ⟨-(sectionP (_root_.Polynomial.X : _root_.Polynomial k) u), ((base M h).gr 1).neg_mem hP.1⟩
    originalFirstPerturbLiteralJetMixedAttach31 M h hP i J n
        (x + M.literalPolyJetPMul31 S h i false false J (show 1 + (n - 1) = n by omega) negA y) +
      originalFirstPerturbLiteralJetMixedLower31 M h (Twist.empty (base M h)) i J n y =
    originalFirstPerturbLiteralJetMixedAttach31 M h hP i J n x +
      originalFirstPerturbLiteralJetMixedLower31 M h N i J n y := by
  intro negA
  let a := originalFirstPerturbLiteralJetPositiveShearCoeff31 M h hP J
  let w := originalFirstPerturbLiteralJetTwistCoeff31 M h N J
  let A := originalFirstPerturbLiteralJetMixedAttach31 M h hP i J n
  let B := originalFirstPerturbLiteralJetMixedLower31 M h (Twist.empty (base M h)) i J n y
  let e : 1 + (n - 1) = n := by omega
  let e' : 1 + (n - 1) = n + 1 - 1 := by omega
  let R : M.literalPolyJetHomTerm31 S h false false J 1 →ₗ[RelativeJetRing k J]
      M.literalPolyJetHomTerm31 S h i false J n :=
    (M.literalPolyJetPMul31 S h i false false J e).flip y
  let s := M.literalPolyJetPMul31 S h i false false J e' w y
  have hN : negA = -a := originalFirstPerturbLiteralJetNegativeShearRep_eq31 M h hP J
  have hR : R negA = -(R a) :=
    (congrArg (fun z : M.literalPolyJetHomTerm31 S h false false J 1 => R z) hN).trans (R.map_neg a)
  have hS : A (R negA) = -s :=
    ((congrArg (fun z : M.literalPolyJetHomTerm31 S h i false J n => A z) hR).trans
      (A.map_neg (R a))).trans
      (congrArg Neg.neg (originalFirstPerturbLiteralJetMixedAttach_positiveShear31 M h hP i J n y))
  have hL : originalFirstPerturbLiteralJetMixedLower31 M h N i J n y = B - s :=
    originalFirstPerturbLiteralJetMixedLower_perturb_delta31 M h N i J n y
  calc
    _ = (A x + A (R negA)) + B :=
      congrArg (fun z : M.literalPolyJetHomTerm31 S h i false J (n + 1 - 1) =>
        z + B) (A.map_add x (R negA))
    _ = (A x + -s) + B :=
      congrArg (fun z : M.literalPolyJetHomTerm31 S h i false J (n + 1 - 1) =>
        (A x + z) + B) hS
    _ = (A x + B) + -s := add_right_comm _ _ _
    _ = A x + (B + -s) := add_assoc _ _ _
    _ = A x + (B - s) :=
      congrArg (fun z : M.literalPolyJetHomTerm31 S h i false J (n + 1 - 1) =>
        A x + z) (sub_eq_add_neg B s).symm
    _ = _ := congrArg (fun z : M.literalPolyJetHomTerm31 S h i false J (n + 1 - 1) =>
      A x + z) hL.symm

#print axioms originalFirstPerturbLiteralJetMixedAttach_positiveShear31
#print axioms originalFirstPerturbLiteralJetMixedShear_lower_row31
end HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family
