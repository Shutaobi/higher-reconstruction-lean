import HigherReconstruction.HHBarCharPolyFirstPerturbLiteralJetMixedAttachChainAtoms31
import HigherReconstruction.HHBarCharPolyFirstPerturbLiteralJetMixedLowerReadAndTransfer31

/-! The original degree-one attaching map is a closed map to the negative
shift on either incoming Bool color. This checks precisely the two
cross entries of the same original join, not the full cochain square. -/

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

theorem originalFirstPerturbLiteralJetAfterAttachCoeff_leftUpper31
    (M : Omission T b) (h : S ⊆ T) {N : Twist (base M h)}
    (hP : Perturb (Twist.empty (base M h)) N
      (sectionP (_root_.Polynomial.X : _root_.Polynomial k) u) (sectionP 1 v))
    (i : Bool) (J : ℕ) (n q : ℤ) (e : 0 + n = q)
    (x : M.literalPolyJetHomTerm31 S h i false J n) :
    let a := originalFirstPerturbLiteralJetAfterAttachCoeff31 M h hP J
    originalFirstPerturbLiteralJetMixedUpper31 M h N i J q
        (M.literalPolyJetPMul31 S h i false false J e a x) =
      M.literalPolyJetPMul31 S h i false false J (show 0 + (n + 1) = q + 1 by omega)
        a (originalFirstPerturbLiteralJetMixedUpper31 M h N i J n x) := by
  intro a
  let w := M.literalPolyJetReduce31 S h false false J 1 ⟨N.w, N.grade⟩
  let F : M.literalPolyJetHomTerm31 S h i false J (n + 1) →ₗ[RelativeJetRing k J]
      M.literalPolyJetHomTerm31 S h i false J (q + 1) :=
    M.literalPolyJetPMul31 S h i false false J (show 0 + (n + 1) = q + 1 by omega) a
  let dx := (M.literalPolyJetArrows31 S h i false J).d n x
  let wx := M.literalPolyJetPMul31 S h i false false J (show 1 + n = n + 1 by omega) w x
  have hd := originalFirstPerturbLiteralJetAfterAttachCoeff_leftD31 M h hP i J n q e x
  have hw := originalFirstPerturbLiteralJetAfterAttachCoeff_leftTwist31 M h hP i J n q e x
  change (M.literalPolyJetArrows31 S h i false J).d q
        (M.literalPolyJetPMul31 S h i false false J e a x) +
      M.literalPolyJetPMul31 S h i false false J (show 1 + q = q + 1 by omega) w
        (M.literalPolyJetPMul31 S h i false false J e a x) = F (dx + wx)
  exact (congrArg₂ (· + ·) hd hw).trans (F.map_add dx wx).symm

/-- Regrade only the degree dictated by the original shifted target of
the same attaching map. The shifted minus is treated separately below. -/
theorem originalFirstPerturbLiteralJetMixedAttach_upper_regrade31
    (M : Omission T b) (h : S ⊆ T) {N : Twist (base M h)}
    (hP : Perturb (Twist.empty (base M h)) N
      (sectionP (_root_.Polynomial.X : _root_.Polynomial k) u) (sectionP 1 v))
    (i : Bool) (J : ℕ) (n : ℤ)
    (x : M.literalPolyJetHomTerm31 S h i false J n) :
    originalFirstPerturbLiteralJetMixedRegrade31 M h i J
        (show n + 1 - 1 + 1 = n + 1 + 1 - 1 by omega)
        (originalFirstPerturbLiteralJetMixedUpper31 M h N i J (n + 1 - 1)
          (originalFirstPerturbLiteralJetMixedAttach31 M h hP i J n x)) =
      originalFirstPerturbLiteralJetMixedAttach31 M h hP i J (n + 1)
        (originalFirstPerturbLiteralJetMixedUpper31 M h N i J n x) := by
  let q := n + 1 - 1
  let e : 0 + n = q := by omega
  let er : q + 1 = n + 1 + 1 - 1 := by omega
  let eP : 0 + (n + 1) = q + 1 := by omega
  let eP' : 0 + (n + 1) = n + 1 + 1 - 1 := by omega
  let a := originalFirstPerturbLiteralJetAfterAttachCoeff31 M h hP J
  let y := originalFirstPerturbLiteralJetMixedUpper31 M h N i J n x
  let g := originalFirstPerturbLiteralJetMixedRegrade31 M h i J er
  have hread := originalFirstPerturbLiteralJetMixedAttach_coeff_read31 M h hP i J n x
  have hu := originalFirstPerturbLiteralJetAfterAttachCoeff_leftUpper31 M h hP i J n q e x
  have hcast : g (M.literalPolyJetPMul31 S h i false false J eP a y) =
      M.literalPolyJetPMul31 S h i false false J eP' a y :=
    originalFirstPerturbLiteralJetMixedRegrade_pmul31 M h i false J (rfl : (0 : ℤ) = 0)
      er eP eP' a y
  calc
    _ = g (originalFirstPerturbLiteralJetMixedUpper31 M h N i J q
        (M.literalPolyJetPMul31 S h i false false J e a x)) :=
      congrArg (fun z : M.literalPolyJetHomTerm31 S h i false J q =>
        g (originalFirstPerturbLiteralJetMixedUpper31 M h N i J q z)) hread
    _ = g (M.literalPolyJetPMul31 S h i false false J eP a y) :=
      congrArg (fun z : M.literalPolyJetHomTerm31 S h i false J (q + 1) => g z) hu
    _ = M.literalPolyJetPMul31 S h i false false J eP' a y := hcast
    _ = _ := (originalFirstPerturbLiteralJetMixedAttach_coeff_read31 M h hP i J (n + 1) y).symm

/-- The exact negative cross term of the same original after differential,
pointwise for each incoming Bool, with no use of a square-zero theorem. -/
theorem originalFirstPerturbLiteralJetMixedAttach_closed_toShift31
    (M : Omission T b) (h : S ⊆ T) {N : Twist (base M h)}
    (hP : Perturb (Twist.empty (base M h)) N
      (sectionP (_root_.Polynomial.X : _root_.Polynomial k) u) (sectionP 1 v))
    (i : Bool) (J : ℕ) (n : ℤ)
    (x : M.literalPolyJetHomTerm31 S h i false J n) :
    originalFirstPerturbLiteralJetMixedLower31 M h N i J (n + 1)
        (originalFirstPerturbLiteralJetMixedAttach31 M h hP i J n x) =
      -(originalFirstPerturbLiteralJetMixedAttach31 M h hP i J (n + 1)
        (originalFirstPerturbLiteralJetMixedUpper31 M h N i J n x)) := by
  let e : n + 1 - 1 + 1 = n + 1 + 1 - 1 := by omega
  let f := originalFirstPerturbLiteralJetMixedRegrade31 M h i J e
  let a := originalFirstPerturbLiteralJetMixedAttach31 M h hP i J n x
  let x' := originalFirstPerturbLiteralJetMixedUpper31 M h N i J (n + 1 - 1) a
  calc
    _ = f (-x') :=
      originalFirstPerturbLiteralJetMixedLower_neg_regrade_apply31 M h N i J (n + 1) e a
    _ = -(f x') := f.map_neg x'
    _ = _ := congrArg Neg.neg (originalFirstPerturbLiteralJetMixedAttach_upper_regrade31 M h hP i J n x)

#print axioms originalFirstPerturbLiteralJetAfterAttachCoeff_leftUpper31
#print axioms originalFirstPerturbLiteralJetMixedAttach_upper_regrade31
#print axioms originalFirstPerturbLiteralJetMixedAttach_closed_toShift31
end HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family
