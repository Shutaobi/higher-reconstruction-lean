import HigherReconstruction.HHBarCharPolyFirstPerturbLiteralJetPerturbCoeffFactor31

/-! The same attaching q(v) commutes with the actual shear q(a). This
reduces the separate original v*a=a*v hypothesis; it does not cancel
q(v) from its previously checked commutation with the after twist. -/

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

open HigherReconstruction.Characteristic.Envelope.Twist (Perturb)

variable {u v : End k I}

theorem originalFirstPerturbLiteralJetAttach_shear_coeff_comm31
    (M : Omission T b) (h : S ⊆ T) {N : Twist (base M h)}
    (hP : Perturb (Twist.empty (base M h)) N
      (sectionP (_root_.Polynomial.X : _root_.Polynomial k) u) (sectionP 1 v))
    (J : ℕ) :
    let a := originalFirstPerturbLiteralJetPositiveShearCoeff31 M h hP J
    let v := originalFirstPerturbLiteralJetAfterAttachCoeff31 M h hP J
    M.literalPolyJetPMul31 S h false false false J (show (0 : ℤ) + 1 = 1 by omega) v a =
      M.literalPolyJetPMul31 S h false false false J (show (1 : ℤ) + 0 = 1 by omega) a v := by
  intro a v₀
  let ap : polySpace k S 1 := ⟨sectionP (_root_.Polynomial.X : _root_.Polynomial k) u, hP.1⟩
  let vp : polySpace k S 0 := ⟨sectionP (1 : _root_.Polynomial k) v, hP.2.1⟩
  let ea : (1 : ℤ) + 0 = 1 := by omega
  let ev : (0 : ℤ) + 1 = 1 := by omega
  let q₁ := M.literalPolyJetReduce31 S h false false J 1
  have hc : pmul S ev vp ap = pmul S ea ap vp :=
    Subtype.ext hP.2.2.2.2.2.2.1
  calc
    _ = q₁ (pmul S ev vp ap) := M.literalPolyJetPMul_mk31 S h false false false J ev vp ap
    _ = q₁ (pmul S ea ap vp) := congrArg (fun z : polySpace k S 1 => q₁ z) hc
    _ = _ := (M.literalPolyJetPMul_mk31 S h false false false J ea ap vp).symm

#print axioms originalFirstPerturbLiteralJetAttach_shear_coeff_comm31
end HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family
