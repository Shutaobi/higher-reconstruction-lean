import HigherReconstruction.HHBarCharPolyFirstPerturbLiteralJetMixedCurvature31
import HigherReconstruction.HHBarCharPolyFirstPerturbLiteralJetMixedLowerReadAndTransfer31

/-! The empty twist reads the actual incoming differential. Comparing
the two original negative regrades isolates only the left twist term
in their shared literal lower output degree. -/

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

theorem originalFirstPerturbLiteralJetMixedUpper_empty31
    (M : Omission T b) (h : S ⊆ T) (i : Bool) (J : ℕ) (n : ℤ)
    (x : M.literalPolyJetHomTerm31 S h i false J n) :
    originalFirstPerturbLiteralJetMixedUpper31 M h (Twist.empty (base M h)) i J n x =
      (M.literalPolyJetArrows31 S h i false J).d n x := by
  let B := Twist.empty (base M h)
  let ap : polySpace k S 1 := ⟨B.w, B.grade⟩
  let q₁ := M.literalPolyJetReduce31 S h false false J 1
  let R : M.literalPolyJetHomTerm31 S h false false J 1 →ₗ[RelativeJetRing k J]
      M.literalPolyJetHomTerm31 S h i false J (n + 1) :=
    (M.literalPolyJetPMul31 S h i false false J (show 1 + n = n + 1 by omega)).flip x
  have ha : ap = 0 := Subtype.ext rfl
  have hq : q₁ ap = 0 := (congrArg (fun z : polySpace k S 1 => q₁ z) ha).trans q₁.map_zero
  have hR : R (q₁ ap) = 0 :=
    (congrArg (fun z : M.literalPolyJetHomTerm31 S h false false J 1 => R z) hq).trans R.map_zero
  change (M.literalPolyJetArrows31 S h i false J).d n x + R (q₁ ap) = _
  rw [hR, add_zero]

theorem originalFirstPerturbLiteralJetMixedLower_perturb_delta31
    (M : Omission T b) (h : S ⊆ T) (W : Twist (base M h))
    (i : Bool) (J : ℕ) (n : ℤ) (y : M.literalPolyJetHomTerm31 S h i false J (n - 1)) :
    originalFirstPerturbLiteralJetMixedLower31 M h W i J n y =
      originalFirstPerturbLiteralJetMixedLower31 M h (Twist.empty (base M h)) i J n y -
        M.literalPolyJetPMul31 S h i false false J (show 1 + (n - 1) = n + 1 - 1 by omega)
          (originalFirstPerturbLiteralJetTwistCoeff31 M h W J) y := by
  let B := Twist.empty (base M h)
  let w := originalFirstPerturbLiteralJetTwistCoeff31 M h W J
  let e : 1 + (n - 1) = n - 1 + 1 := by omega
  let e' : 1 + (n - 1) = n + 1 - 1 := by omega
  let et : n - 1 + 1 = n + 1 - 1 := by omega
  let g := originalFirstPerturbLiteralJetMixedRegrade31 M h i J et
  let dy := (M.literalPolyJetArrows31 S h i false J).d (n - 1) y
  let wy := M.literalPolyJetPMul31 S h i false false J e w y
  have h0 : originalFirstPerturbLiteralJetMixedLower31 M h B i J n y = g (-dy) :=
    (originalFirstPerturbLiteralJetMixedLower_neg_regrade_apply31 M h B i J n et y).trans
      (congrArg (fun z : M.literalPolyJetHomTerm31 S h i false J (n - 1 + 1) =>
        g (-z)) (originalFirstPerturbLiteralJetMixedUpper_empty31 M h i J (n - 1) y))
  have hw : g wy = M.literalPolyJetPMul31 S h i false false J e' w y :=
    originalFirstPerturbLiteralJetMixedRegrade_pmul31 M h i false J (rfl : (1 : ℤ) = 1) et e e' w y
  calc
    _ = g (-(dy + wy)) :=
      originalFirstPerturbLiteralJetMixedLower_neg_regrade_apply31 M h W i J n et y
    _ = g (-dy) + g (-wy) :=
      (congrArg (fun z : M.literalPolyJetHomTerm31 S h i false J (n - 1 + 1) =>
        g z) (neg_add dy wy)).trans (g.map_add (-dy) (-wy))
    _ = originalFirstPerturbLiteralJetMixedLower31 M h B i J n y +
        -(M.literalPolyJetPMul31 S h i false false J e' w y) :=
      congrArg₂ (· + ·) h0.symm ((g.map_neg wy).trans (congrArg Neg.neg hw))
    _ = _ := (sub_eq_add_neg _ _).symm

#print axioms originalFirstPerturbLiteralJetMixedUpper_empty31
#print axioms originalFirstPerturbLiteralJetMixedLower_perturb_delta31
end HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family
