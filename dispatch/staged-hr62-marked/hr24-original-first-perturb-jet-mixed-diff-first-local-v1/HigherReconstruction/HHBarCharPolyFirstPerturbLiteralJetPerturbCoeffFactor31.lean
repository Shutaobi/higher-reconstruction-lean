import HigherReconstruction.HHBarCharPolyFirstPerturbLiteralJetMixedCurvature31
import HigherReconstruction.HHBarCharPolyFirstPerturbLiteralJetMixedAttachCoefficient31

/-! The ordered coefficient calculation underlying the original
first perturbation, on the same literal jet. The positive coefficient
and its actual negative polynomial shear representative use the same q. -/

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

def originalFirstPerturbLiteralJetPositiveShearCoeff31
    (M : Omission T b) (h : S ⊆ T) {N : Twist (base M h)}
    (hP : Perturb (Twist.empty (base M h)) N
      (sectionP (_root_.Polynomial.X : _root_.Polynomial k) u) (sectionP 1 v))
    (J : ℕ) : M.literalPolyJetHomTerm31 S h false false J 1 :=
  M.literalPolyJetReduce31 S h false false J 1
    ⟨sectionP (_root_.Polynomial.X : _root_.Polynomial k) u, hP.1⟩

theorem originalFirstPerturbLiteralJetNegativeShearRep_eq31
    (M : Omission T b) (h : S ⊆ T) {N : Twist (base M h)}
    (hP : Perturb (Twist.empty (base M h)) N
      (sectionP (_root_.Polynomial.X : _root_.Polynomial k) u) (sectionP 1 v))
    (J : ℕ) :
    M.literalPolyJetReduce31 S h false false J 1
        ⟨-(sectionP (_root_.Polynomial.X : _root_.Polynomial k) u), ((base M h).gr 1).neg_mem hP.1⟩ =
      -(originalFirstPerturbLiteralJetPositiveShearCoeff31 M h hP J) :=
  (M.literalPolyJetReduce31 S h false false J 1).map_neg
    (⟨sectionP (_root_.Polynomial.X : _root_.Polynomial k) u, hP.1⟩ : polySpace k S 1)

private theorem originalFirstPerturb_empty_twist_factor31
    (M : Omission T b) (h : S ⊆ T) {N : Twist (base M h)}
    (hP : Perturb (Twist.empty (base M h)) N
      (sectionP (_root_.Polynomial.X : _root_.Polynomial k) u) (sectionP 1 v)) :
    N.w = sectionP (_root_.Polynomial.X : _root_.Polynomial k) u *
      sectionP (1 : _root_.Polynomial k) v := by
  obtain ⟨_, _, _, _, _, _, _, _, _, hw⟩ := hP
  change N.w = (0 : k → ordinary k I) + sectionP (_root_.Polynomial.X : _root_.Polynomial k) u *
    sectionP (1 : _root_.Polynomial k) v at hw
  simpa only [zero_add] using hw

/-- The final relation of the original chosen first Perturb, with the
before twist empty, reduces in the order a*v used by hP.diff. -/
theorem originalFirstPerturbLiteralJetTwistCoeff_factor31
    (M : Omission T b) (h : S ⊆ T) {N : Twist (base M h)}
    (hP : Perturb (Twist.empty (base M h)) N
      (sectionP (_root_.Polynomial.X : _root_.Polynomial k) u) (sectionP 1 v))
    (J : ℕ) :
    originalFirstPerturbLiteralJetTwistCoeff31 M h N J =
      M.literalPolyJetPMul31 S h false false false J (show (1 : ℤ) + 0 = 1 by omega)
        (originalFirstPerturbLiteralJetPositiveShearCoeff31 M h hP J)
        (originalFirstPerturbLiteralJetAfterAttachCoeff31 M h hP J) := by
  let ap : polySpace k S 1 := ⟨sectionP (_root_.Polynomial.X : _root_.Polynomial k) u, hP.1⟩
  let vp : polySpace k S 0 := ⟨sectionP (1 : _root_.Polynomial k) v, hP.2.1⟩
  let wp : polySpace k S 1 := ⟨N.w, N.grade⟩
  let e : (1 : ℤ) + 0 = 1 := by omega
  let q₁ := M.literalPolyJetReduce31 S h false false J 1
  have hw : wp = pmul S e ap vp :=
    Subtype.ext (originalFirstPerturb_empty_twist_factor31 M h hP)
  calc
    _ = q₁ (pmul S e ap vp) := congrArg (fun z : polySpace k S 1 => q₁ z) hw
    _ = _ := (M.literalPolyJetPMul_mk31 S h false false false J e ap vp).symm

#print axioms originalFirstPerturbLiteralJetPositiveShearCoeff31
#print axioms originalFirstPerturbLiteralJetNegativeShearRep_eq31
#print axioms originalFirstPerturbLiteralJetTwistCoeff_factor31
end HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family
