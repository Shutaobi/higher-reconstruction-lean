import HigherReconstruction.HHBarCharPolyFirstPerturbLiteralJetMixedLower31

/-! Put the three actual mixed entries of the original after join into its
literal two-coordinate map. There is no square-zero or right-action input. -/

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

abbrev originalFirstPerturbLiteralJetMixedPairTerm31 (M : Omission T b) (h : S ⊆ T)
    (i : Bool) (J : ℕ) (n : ℤ) :=
  M.literalPolyJetHomTerm31 S h i false J n ×
    M.literalPolyJetHomTerm31 S h i false J (n - 1)

def originalFirstPerturbLiteralJetMixedAfterD31 (M : Omission T b) (h : S ⊆ T)
    {N : Twist (base M h)}
    (hP : Perturb (Twist.empty (base M h)) N
      (sectionP (_root_.Polynomial.X : _root_.Polynomial k) u) (sectionP 1 v))
    (i : Bool) (J : ℕ) (n : ℤ) :
    originalFirstPerturbLiteralJetMixedPairTerm31 M h i J n →ₗ[RelativeJetRing k J]
      originalFirstPerturbLiteralJetMixedPairTerm31 M h i J (n + 1) :=
  let f := LinearMap.fst (RelativeJetRing k J)
    (M.literalPolyJetHomTerm31 S h i false J n) (M.literalPolyJetHomTerm31 S h i false J (n - 1))
  let g := LinearMap.snd (RelativeJetRing k J)
    (M.literalPolyJetHomTerm31 S h i false J n) (M.literalPolyJetHomTerm31 S h i false J (n - 1))
  let U := originalFirstPerturbLiteralJetMixedUpper31 M h N i J n
  let A := originalFirstPerturbLiteralJetMixedAttach31 M h hP i J n
  let L := originalFirstPerturbLiteralJetMixedLower31 M h N i J n
  (U.comp f).prod (A.comp f + L.comp g)

theorem originalFirstPerturbLiteralJetMixedAfterD_apply31 (M : Omission T b) (h : S ⊆ T)
    {N : Twist (base M h)}
    (hP : Perturb (Twist.empty (base M h)) N
      (sectionP (_root_.Polynomial.X : _root_.Polynomial k) u) (sectionP 1 v))
    (i : Bool) (J : ℕ) (n : ℤ) (z : originalFirstPerturbLiteralJetMixedPairTerm31 M h i J n) :
    originalFirstPerturbLiteralJetMixedAfterD31 M h hP i J n z =
      (originalFirstPerturbLiteralJetMixedUpper31 M h N i J n z.1,
        originalFirstPerturbLiteralJetMixedAttach31 M h hP i J n z.1 +
          originalFirstPerturbLiteralJetMixedLower31 M h N i J n z.2) := rfl

/-- At the literal old input label, this is exactly the previously checked
original after pair differential, not just an isomorphic map. -/
theorem originalFirstPerturbLiteralJetMixedAfterD_false31 (M : Omission T b) (h : S ⊆ T)
    {N : Twist (base M h)}
    (hP : Perturb (Twist.empty (base M h)) N
      (sectionP (_root_.Polynomial.X : _root_.Polynomial k) u) (sectionP 1 v))
    (J : ℕ) (n : ℤ) (z : originalFirstPerturbLiteralJetMixedPairTerm31 M h false J n) :
    originalFirstPerturbLiteralJetMixedAfterD31 M h hP false J n z =
      originalFirstPerturbLiteralJetAfterD31 M h hP J n z :=
  (originalFirstPerturbLiteralJetMixedAfterD_apply31 M h hP false J n z).trans
    (Prod.ext (originalFirstPerturbLiteralJetMixedUpper_false31 M h hP J n z.1 z.2)
      (originalFirstPerturbLiteralJetMixedLower_false_after31 M h hP J n z.1 z.2))

#print axioms originalFirstPerturbLiteralJetMixedPairTerm31
#print axioms originalFirstPerturbLiteralJetMixedAfterD31
#print axioms originalFirstPerturbLiteralJetMixedAfterD_apply31
#print axioms originalFirstPerturbLiteralJetMixedAfterD_false31
end HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family
