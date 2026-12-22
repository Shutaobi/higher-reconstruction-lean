import HigherReconstruction.HHBarCharPolyFirstPerturbLiteralJetMixedAfterD31
import HigherReconstruction.HHBarCharPolyFirstPerturbLiteralJetPerturbCoeffFactor31

/-! The literal positive unshift of the original first perturbation, on
either incoming Bool pair. Its coefficient is the reduction of the very
same polynomial used in the old before-to-after unshift, with no chain
or inverse assertion in this file. -/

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

def originalFirstPerturbLiteralJetMixedUnshift31 (M : Omission T b) (h : S ⊆ T)
    {N : Twist (base M h)}
    (hP : Perturb (Twist.empty (base M h)) N
      (sectionP (_root_.Polynomial.X : _root_.Polynomial k) u) (sectionP 1 v))
    (i : Bool) (J : ℕ) (n : ℤ) :
    originalFirstPerturbLiteralJetMixedPairTerm31 M h i J n →ₗ[RelativeJetRing k J]
      originalFirstPerturbLiteralJetMixedPairTerm31 M h i J n :=
  let f : originalFirstPerturbLiteralJetMixedPairTerm31 M h i J n →ₗ[RelativeJetRing k J]
      M.literalPolyJetHomTerm31 S h i false J n :=
    LinearMap.fst (RelativeJetRing k J)
      (M.literalPolyJetHomTerm31 S h i false J n) (M.literalPolyJetHomTerm31 S h i false J (n - 1))
  let g : originalFirstPerturbLiteralJetMixedPairTerm31 M h i J n →ₗ[RelativeJetRing k J]
      M.literalPolyJetHomTerm31 S h i false J (n - 1) :=
    LinearMap.snd (RelativeJetRing k J)
      (M.literalPolyJetHomTerm31 S h i false J n) (M.literalPolyJetHomTerm31 S h i false J (n - 1))
  let A : M.literalPolyJetHomTerm31 S h i false J (n - 1) →ₗ[RelativeJetRing k J]
      M.literalPolyJetHomTerm31 S h i false J n :=
    M.literalPolyJetPMul31 S h i false false J (show 1 + (n - 1) = n by omega)
      (originalFirstPerturbLiteralJetPositiveShearCoeff31 M h hP J)
  (f + A.comp g).prod g

theorem originalFirstPerturbLiteralJetMixedUnshift_apply31 (M : Omission T b) (h : S ⊆ T)
    {N : Twist (base M h)}
    (hP : Perturb (Twist.empty (base M h)) N
      (sectionP (_root_.Polynomial.X : _root_.Polynomial k) u) (sectionP 1 v))
    (i : Bool) (J : ℕ) (n : ℤ) (z : originalFirstPerturbLiteralJetMixedPairTerm31 M h i J n) :
    originalFirstPerturbLiteralJetMixedUnshift31 M h hP i J n z =
      (z.1 + M.literalPolyJetPMul31 S h i false false J (show 1 + (n - 1) = n by omega)
        (originalFirstPerturbLiteralJetPositiveShearCoeff31 M h hP J) z.2, z.2) := rfl

#print axioms originalFirstPerturbLiteralJetMixedUnshift31
#print axioms originalFirstPerturbLiteralJetMixedUnshift_apply31
end HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family
