import HigherReconstruction.HHBarCharPolyFirstPerturbLiteralJetMixedUnshift31
import HigherReconstruction.HHBarCharPolyFirstPerturbLiteralJetMixedShear31

/-! Same block, opposite original signs: the two genuine mixed jet
shears are inverse on every element of the original graded pair. No
upper, lower, differential or chain identity is an input. -/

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

theorem originalFirstPerturbLiteralJetMixedShear_inverse31
    (M : Omission T b) (h : S ⊆ T) {N : Twist (base M h)}
    (hP : Perturb (Twist.empty (base M h)) N
      (sectionP (_root_.Polynomial.X : _root_.Polynomial k) u) (sectionP 1 v))
    (i : Bool) (J : ℕ) (n : ℤ) (z : originalFirstPerturbLiteralJetMixedPairTerm31 M h i J n) :
    originalFirstPerturbLiteralJetMixedUnshift31 M h hP i J n
        (originalFirstPerturbLiteralJetMixedShear31 M h hP i J n z) = z ∧
      originalFirstPerturbLiteralJetMixedShear31 M h hP i J n
        (originalFirstPerturbLiteralJetMixedUnshift31 M h hP i J n z) = z := by
  let S₀ := originalFirstPerturbLiteralJetMixedShear31 M h hP i J n
  let U := originalFirstPerturbLiteralJetMixedUnshift31 M h hP i J n
  let a := originalFirstPerturbLiteralJetPositiveShearCoeff31 M h hP J
  let b := originalFirstPerturbLiteralJetMixedShearCoeff31 M h hP J
  let e : 1 + (n - 1) = n := by omega
  let R : M.literalPolyJetHomTerm31 S h false false J 1 →ₗ[RelativeJetRing k J]
      M.literalPolyJetHomTerm31 S h i false J n :=
    (M.literalPolyJetPMul31 S h i false false J e).flip z.2
  let A := R a
  let B := R b
  have hb : b = -a := originalFirstPerturbLiteralJetNegativeShearRep_eq31 M h hP J
  have hB : B = -A :=
    (congrArg (fun w : M.literalPolyJetHomTerm31 S h false false J 1 => R w) hb).trans (R.map_neg a)
  have hs : S₀ z = (z.1 + B, z.2) := originalFirstPerturbLiteralJetMixedShear_apply31 M h hP i J n z
  have hu : U z = (z.1 + A, z.2) := originalFirstPerturbLiteralJetMixedUnshift_apply31 M h hP i J n z
  have hUA : z.1 + B + A = z.1 := by rw [hB, add_assoc, neg_add_cancel, add_zero]
  have hSU : z.1 + A + B = z.1 := by rw [hB, add_assoc, add_neg_cancel, add_zero]
  constructor
  · calc
      _ = U (z.1 + B, z.2) :=
        congrArg (fun w : originalFirstPerturbLiteralJetMixedPairTerm31 M h i J n => U w) hs
      _ = (z.1 + B + A, z.2) :=
        originalFirstPerturbLiteralJetMixedUnshift_apply31 M h hP i J n (z.1 + B, z.2)
      _ = _ := Prod.ext hUA rfl
  · calc
      _ = S₀ (z.1 + A, z.2) :=
        congrArg (fun w : originalFirstPerturbLiteralJetMixedPairTerm31 M h i J n => S₀ w) hu
      _ = (z.1 + A + B, z.2) :=
        originalFirstPerturbLiteralJetMixedShear_apply31 M h hP i J n (z.1 + A, z.2)
      _ = _ := Prod.ext hSU rfl

#print axioms originalFirstPerturbLiteralJetMixedShear_inverse31
end HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family
