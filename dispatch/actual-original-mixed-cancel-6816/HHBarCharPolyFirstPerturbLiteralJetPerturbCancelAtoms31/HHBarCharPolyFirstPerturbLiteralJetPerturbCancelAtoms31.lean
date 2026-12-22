import HigherReconstruction.HHBarCharPolyFirstPerturbLiteralJetMixedAttachCoefficient31
import HigherReconstruction.HHBarCharPolyJetMixedDifferential31

/-! The degree-one shear coefficient stays closed and square-zero after
the same literal q, and the bare incoming differential anticommutes
with its left action. This uses no twist factor or chosen shear map. -/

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

theorem originalFirstPerturbLiteralJetPositiveShearRep_closed31
    (M : Omission T b) (h : S ⊆ T) {N : Twist (base M h)}
    (hP : Perturb (Twist.empty (base M h)) N
      (sectionP (_root_.Polynomial.X : _root_.Polynomial k) u) (sectionP 1 v))
    (J : ℕ) :
    (M.literalPolyJetArrows31 S h false false J).d 1
      (M.literalPolyJetReduce31 S h false false J 1
        ⟨sectionP (_root_.Polynomial.X : _root_.Polynomial k) u, hP.1⟩) = 0 := by
  let a : polySpace k S 1 := ⟨sectionP (_root_.Polynomial.X : _root_.Polynomial k) u, hP.1⟩
  let da : polySpace k S ((1 : ℤ) + 1) := (M.morphisms false false S h).d 1 a
  let q₂ := M.literalPolyJetReduce31 S h false false J ((1 : ℤ) + 1)
  have ha : da = 0 := by
    apply Subtype.ext
    change (base M h).d (sectionP (_root_.Polynomial.X : _root_.Polynomial k) u) =
      (0 : k → ordinary k I)
    exact hP.2.2.1
  calc
    _ = q₂ da := M.literalPolyJetD_reduce31 S h false false J 1 a
    _ = q₂ 0 := congrArg (fun z : polySpace k S ((1 : ℤ) + 1) => q₂ z) ha
    _ = _ := q₂.map_zero

theorem originalFirstPerturbLiteralJetPositiveShearRep_square31
    (M : Omission T b) (h : S ⊆ T) {N : Twist (base M h)}
    (hP : Perturb (Twist.empty (base M h)) N
      (sectionP (_root_.Polynomial.X : _root_.Polynomial k) u) (sectionP 1 v))
    (J : ℕ) :
    let a := M.literalPolyJetReduce31 S h false false J 1
      ⟨sectionP (_root_.Polynomial.X : _root_.Polynomial k) u, hP.1⟩
    M.literalPolyJetPMul31 S h false false false J (rfl : (1 : ℤ) + 1 = 1 + 1) a a = 0 := by
  intro a
  let ap : polySpace k S 1 := ⟨sectionP (_root_.Polynomial.X : _root_.Polynomial k) u, hP.1⟩
  let aa : polySpace k S ((1 : ℤ) + 1) := pmul S rfl ap ap
  let q₂ := M.literalPolyJetReduce31 S h false false J ((1 : ℤ) + 1)
  have hAA : aa = 0 := by
    apply Subtype.ext
    change sectionP (_root_.Polynomial.X : _root_.Polynomial k) u *
      sectionP (_root_.Polynomial.X : _root_.Polynomial k) u = (0 : k → ordinary k I)
    exact hP.2.2.2.2.1
  calc
    _ = q₂ aa := M.literalPolyJetPMul_mk31 S h false false false J rfl ap ap
    _ = q₂ 0 := congrArg (fun z : polySpace k S ((1 : ℤ) + 1) => q₂ z) hAA
    _ = _ := q₂.map_zero

/-- The odd incidence sign is the original DiagonalWeights.twist 1 in
the actual mixed differential Leibniz law, for either incoming label. -/
theorem originalFirstPerturbLiteralJetPositiveShearRep_bare_cancel31
    (M : Omission T b) (h : S ⊆ T) {N : Twist (base M h)}
    (hP : Perturb (Twist.empty (base M h)) N
      (sectionP (_root_.Polynomial.X : _root_.Polynomial k) u) (sectionP 1 v))
    (i : Bool) (J : ℕ) (p t : ℤ) (e : 1 + p = t)
    (x : M.literalPolyJetHomTerm31 S h i false J p) :
    let a := M.literalPolyJetReduce31 S h false false J 1
      ⟨sectionP (_root_.Polynomial.X : _root_.Polynomial k) u, hP.1⟩
    (M.literalPolyJetArrows31 S h i false J).d t (M.literalPolyJetPMul31 S h i false false J e a x) =
      -(M.literalPolyJetPMul31 S h i false false J (show 1 + (p + 1) = t + 1 by omega)
        a ((M.literalPolyJetArrows31 S h i false J).d p x)) := by
  intro a
  let da := (M.literalPolyJetArrows31 S h false false J).d 1 a
  let z := M.literalPolyJetPMul31 S h i false false J (show 1 + (p + 1) = t + 1 by omega)
    a ((M.literalPolyJetArrows31 S h i false J).d p x)
  let R : M.literalPolyJetHomTerm31 S h false false J ((1 : ℤ) + 1) →ₗ[RelativeJetRing k J]
      M.literalPolyJetHomTerm31 S h i false J (t + 1) :=
    (M.literalPolyJetPMul31 S h i false false J (show (1 : ℤ) + 1 + p = t + 1 by omega)).flip x
  have ha : da = 0 := originalFirstPerturbLiteralJetPositiveShearRep_closed31 M h hP J
  have hR : R da = 0 :=
    (congrArg (fun b : M.literalPolyJetHomTerm31 S h false false J ((1 : ℤ) + 1) =>
      R b) ha).trans R.map_zero
  calc
    _ = R da + _root_.HigherReconstruction.DiagonalWeights.twist 1 z :=
      M.literalPolyJetD_pmul31 S h i false false J e a x
    _ = 0 + -z := congrArg₂ (· + ·) hR
      (show _root_.HigherReconstruction.DiagonalWeights.twist 1 z = -z from rfl)
    _ = _ := zero_add (-z)

#print axioms originalFirstPerturbLiteralJetPositiveShearRep_closed31
#print axioms originalFirstPerturbLiteralJetPositiveShearRep_square31
#print axioms originalFirstPerturbLiteralJetPositiveShearRep_bare_cancel31
end HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family
