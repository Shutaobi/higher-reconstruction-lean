import HigherReconstruction.HHBarCharPolyFirstPerturbLiteralJetMixedShearUpperIncidence31
import HigherReconstruction.HHBarCharPolyFirstPerturbLiteralJetMixedPerturbDiff31

/-! The exact top coordinate of the original mixed paired shear chain
identity. Here the before top map is the bare differential of the same
incoming Hom. No before square or Natural is asserted. -/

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

theorem originalFirstPerturbLiteralJetMixedShear_upper_row31
    (M : Omission T b) (h : S ⊆ T) {N : Twist (base M h)}
    (hP : Perturb (Twist.empty (base M h)) N
      (sectionP (_root_.Polynomial.X : _root_.Polynomial k) u) (sectionP 1 v))
    (i : Bool) (J : ℕ) (n : ℤ)
    (z : originalFirstPerturbLiteralJetMixedPairTerm31 M h i J n) :
    (M.literalPolyJetArrows31 S h i false J).d n
        (originalFirstPerturbLiteralJetMixedShear31 M h hP i J n z).1 =
      (originalFirstPerturbLiteralJetMixedShear31 M h hP i J (n + 1)
        (originalFirstPerturbLiteralJetMixedAfterD31 M h hP i J n z)).1 := by
  let a := originalFirstPerturbLiteralJetPositiveShearCoeff31 M h hP J
  let b := originalFirstPerturbLiteralJetMixedShearCoeff31 M h hP J
  let e : 1 + (n + 1 - 1) = n + 1 := by omega
  let P : M.literalPolyJetHomTerm31 S h i false J (n + 1 - 1) →ₗ[RelativeJetRing k J]
      M.literalPolyJetHomTerm31 S h i false J (n + 1) :=
    M.literalPolyJetPMul31 S h i false false J e a
  let Q : M.literalPolyJetHomTerm31 S h i false J (n + 1 - 1) →ₗ[RelativeJetRing k J]
      M.literalPolyJetHomTerm31 S h i false J (n + 1) :=
    M.literalPolyJetPMul31 S h i false false J e b
  let d := (M.literalPolyJetArrows31 S h i false J).d n
  let w := M.literalPolyJetPMul31 S h i false false J (show 1 + (n - 1) = n by omega) b z.2
  let u := originalFirstPerturbLiteralJetMixedUpper31 M h N i J n z.1
  let v := originalFirstPerturbLiteralJetMixedAttach31 M h hP i J n z.1
  let l := originalFirstPerturbLiteralJetMixedLower31 M h N i J n z.2
  let z' := originalFirstPerturbLiteralJetMixedAfterD31 M h hP i J n z
  have hs : (originalFirstPerturbLiteralJetMixedShear31 M h hP i J n z).1 = z.1 + w :=
    congrArg (fun p : originalFirstPerturbLiteralJetMixedPairTerm31 M h i J n => p.1)
      (originalFirstPerturbLiteralJetMixedShear_apply31 M h hP i J n z)
  have hR : (originalFirstPerturbLiteralJetMixedShear31 M h hP i J (n + 1) z').1 =
      u + Q (v + l) := by
    calc
      _ = z'.1 + Q z'.2 :=
        congrArg (fun p : originalFirstPerturbLiteralJetMixedPairTerm31 M h i J (n + 1) => p.1)
          (originalFirstPerturbLiteralJetMixedShear_apply31 M h hP i J (n + 1) z')
      _ = _ := congrArg (fun p : originalFirstPerturbLiteralJetMixedPairTerm31 M h i J (n + 1) =>
        p.1 + Q p.2) (originalFirstPerturbLiteralJetMixedAfterD_apply31 M h hP i J n z)
  have hDiff : u = d z.1 + P v :=
    originalFirstPerturbLiteralJetMixedUpper_perturb_diff31 M h hP i J n z.1
  have hV : Q v = -(P v) :=
    originalFirstPerturbLiteralJetMixedShearCoeff_left_neg31 M h hP i J (n + 1 - 1) (n + 1) e v
  have hTop : u + Q (v + l) = d z.1 + Q l := by
    have hc : P v + (-(P v) + Q l) = Q l := by
      rw [← add_assoc, add_neg_cancel, zero_add]
    calc
      _ = (d z.1 + P v) + (Q v + Q l) := congrArg₂ (· + ·) hDiff (Q.map_add v l)
      _ = (d z.1 + P v) + (-(P v) + Q l) :=
        congrArg (fun x : M.literalPolyJetHomTerm31 S h i false J (n + 1) =>
          (d z.1 + P v) + (x + Q l)) hV
      _ = d z.1 + (P v + (-(P v) + Q l)) := add_assoc _ _ _
      _ = _ := congrArg (fun x : M.literalPolyJetHomTerm31 S h i false J (n + 1) =>
        d z.1 + x) hc
  calc
    _ = d (z.1 + w) := congrArg (fun x : M.literalPolyJetHomTerm31 S h i false J n => d x) hs
    _ = d z.1 + d w := d.map_add z.1 w
    _ = d z.1 + Q l :=
      congrArg (fun x : M.literalPolyJetHomTerm31 S h i false J (n + 1) => d z.1 + x)
        (originalFirstPerturbLiteralJetMixedShear_upper_incidence31 M h hP i J n z.2)
    _ = u + Q (v + l) := hTop.symm
    _ = _ := hR.symm

#print axioms originalFirstPerturbLiteralJetMixedShear_upper_row31
end HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family
