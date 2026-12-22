import HigherReconstruction.HHBarCharPolyFirstPerturbLiteralJetMixedLowerReadAndTransfer31

/-! Transport the original negative shifted square to the identical
unshifted upper square. This is independent of the curvature relation
and of the attaching map. -/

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

theorem originalFirstPerturbLiteralJetMixedUpper_regrade31
    (M : Omission T b) (h : S ⊆ T) (W : Twist (base M h))
    (i : Bool) (J : ℕ) {p q : ℤ} (e : p = q)
    (x : M.literalPolyJetHomTerm31 S h i false J p) :
    originalFirstPerturbLiteralJetMixedUpper31 M h W i J q
        (originalFirstPerturbLiteralJetMixedRegrade31 M h i J e x) =
      originalFirstPerturbLiteralJetMixedRegrade31 M h i J (congrArg (fun t : ℤ => t + 1) e)
        (originalFirstPerturbLiteralJetMixedUpper31 M h W i J p x) := by
  subst q
  rfl

/-- Both negative signs are retained until they cancel. The two casts
are the exact degree equalities of the original shifted lower entry. -/
theorem originalFirstPerturbLiteralJetMixedLower_sq_regrade31
    (M : Omission T b) (h : S ⊆ T) (W : Twist (base M h))
    (i : Bool) (J : ℕ) (n : ℤ) (x : M.literalPolyJetHomTerm31 S h i false J (n - 1)) :
    originalFirstPerturbLiteralJetMixedLower31 M h W i J (n + 1)
        (originalFirstPerturbLiteralJetMixedLower31 M h W i J n x) =
      originalFirstPerturbLiteralJetMixedRegrade31 M h i J
        (show n + 1 - 1 + 1 = n + 1 + 1 - 1 by omega)
        (originalFirstPerturbLiteralJetMixedRegrade31 M h i J
          (show n - 1 + 1 + 1 = n + 1 - 1 + 1 by omega)
          (originalFirstPerturbLiteralJetMixedUpper31 M h W i J (n - 1 + 1)
            (originalFirstPerturbLiteralJetMixedUpper31 M h W i J (n - 1) x))) := by
  let ep : n - 1 + 1 = n + 1 - 1 := by omega
  let eq : n + 1 - 1 + 1 = n + 1 + 1 - 1 := by omega
  let r := originalFirstPerturbLiteralJetMixedRegrade31 M h i J ep
  let s := originalFirstPerturbLiteralJetMixedRegrade31 M h i J (congrArg (fun t : ℤ => t + 1) ep)
  let f := originalFirstPerturbLiteralJetMixedRegrade31 M h i J eq
  let a := originalFirstPerturbLiteralJetMixedUpper31 M h W i J (n - 1) x
  let b := originalFirstPerturbLiteralJetMixedUpper31 M h W i J (n - 1 + 1) a
  let y := originalFirstPerturbLiteralJetMixedLower31 M h W i J n x
  have hy : y = r (-a) :=
    originalFirstPerturbLiteralJetMixedLower_neg_regrade_apply31 M h W i J n ep x
  have hU : originalFirstPerturbLiteralJetMixedUpper31 M h W i J (n + 1 - 1) y = -(s b) := by
    calc
      _ = originalFirstPerturbLiteralJetMixedUpper31 M h W i J (n + 1 - 1) (r (-a)) :=
        congrArg (fun z : M.literalPolyJetHomTerm31 S h i false J (n + 1 - 1) =>
          originalFirstPerturbLiteralJetMixedUpper31 M h W i J (n + 1 - 1) z) hy
      _ = s (originalFirstPerturbLiteralJetMixedUpper31 M h W i J (n - 1 + 1) (-a)) :=
        originalFirstPerturbLiteralJetMixedUpper_regrade31 M h W i J ep (-a)
      _ = s (-b) :=
        congrArg (fun z : M.literalPolyJetHomTerm31 S h i false J (n - 1 + 1 + 1) =>
          s z) ((originalFirstPerturbLiteralJetMixedUpper31 M h W i J (n - 1 + 1)).map_neg a)
      _ = _ := s.map_neg b
  calc
    _ = f (-(originalFirstPerturbLiteralJetMixedUpper31 M h W i J (n + 1 - 1) y)) :=
      originalFirstPerturbLiteralJetMixedLower_neg_regrade_apply31 M h W i J (n + 1) eq y
    _ = f (-(-(s b))) :=
      congrArg (fun z : M.literalPolyJetHomTerm31 S h i false J (n + 1 - 1 + 1) => f (-z)) hU
    _ = _ := congrArg (fun z : M.literalPolyJetHomTerm31 S h i false J (n + 1 - 1 + 1) =>
      f z) (neg_neg (s b))

#print axioms originalFirstPerturbLiteralJetMixedUpper_regrade31
#print axioms originalFirstPerturbLiteralJetMixedLower_sq_regrade31
end HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family
