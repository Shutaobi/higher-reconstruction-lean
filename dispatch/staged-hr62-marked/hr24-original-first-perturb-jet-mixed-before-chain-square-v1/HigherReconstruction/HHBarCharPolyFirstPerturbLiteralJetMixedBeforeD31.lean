import HigherReconstruction.HHBarCharPolyFirstPerturbLiteralJetMixedAfterD31

/-! The literal original before map, degreewise on both actual incoming Bool labels.
This is just the map and its read; square-zero is not used. -/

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


/-- The old bare upper differential and unchanged attaching map, with the
negative shift of the empty twist. All entries are on the actual mixed pair. -/
def originalFirstPerturbLiteralJetMixedBeforeD31 (M : Omission T b) (h : S ⊆ T)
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
  let d : M.literalPolyJetHomTerm31 S h i false J n →ₗ[RelativeJetRing k J]
      M.literalPolyJetHomTerm31 S h i false J (n + 1) :=
    (M.literalPolyJetArrows31 S h i false J).d n
  let a := originalFirstPerturbLiteralJetMixedAttach31 M h hP i J n
  let l := originalFirstPerturbLiteralJetMixedLower31 M h (Twist.empty (base M h)) i J n
  (d.comp f).prod (a.comp f + l.comp g)

theorem originalFirstPerturbLiteralJetMixedBeforeD_apply31 (M : Omission T b) (h : S ⊆ T)
    {N : Twist (base M h)}
    (hP : Perturb (Twist.empty (base M h)) N
      (sectionP (_root_.Polynomial.X : _root_.Polynomial k) u) (sectionP 1 v))
    (i : Bool) (J : ℕ) (n : ℤ)
    (z : originalFirstPerturbLiteralJetMixedPairTerm31 M h i J n) :
    originalFirstPerturbLiteralJetMixedBeforeD31 M h hP i J n z =
      ((M.literalPolyJetArrows31 S h i false J).d n z.1,
        originalFirstPerturbLiteralJetMixedAttach31 M h hP i J n z.1 +
          originalFirstPerturbLiteralJetMixedLower31 M h (Twist.empty (base M h)) i J n z.2) := rfl

#print axioms originalFirstPerturbLiteralJetMixedBeforeD31
#print axioms originalFirstPerturbLiteralJetMixedBeforeD_apply31

end HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family
