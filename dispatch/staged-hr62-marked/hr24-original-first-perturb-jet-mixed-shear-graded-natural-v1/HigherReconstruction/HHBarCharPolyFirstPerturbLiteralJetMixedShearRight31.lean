import HigherReconstruction.HHBarCharPolyFirstPerturbLiteralJetMixedShear31
import HigherReconstruction.HHBarCharPolyFirstPerturbLiteralJetMixedRightBilinear31
import HigherReconstruction.HHBarCharPolyJetAssocRightDegree31

/-! The exact original shear respects the genuine coefficient-first
mixed right action degreewise. This is the graded naturality field,
separate from the before/after differential or an inverse. -/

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

theorem originalFirstPerturbLiteralJetMixedShear_right31
    (M : Omission T b) (h : S ⊆ T) {N : Twist (base M h)}
    (hP : Perturb (Twist.empty (base M h)) N
      (sectionP (_root_.Polynomial.X : _root_.Polynomial k) u) (sectionP 1 v))
    (i j : Bool) (J : ℕ) (n m t : ℤ) (e : n + m = t)
    (c : M.literalPolyJetHomTerm31 S h i j J m)
    (z : originalFirstPerturbLiteralJetMixedPairTerm31 M h j J n) :
    originalFirstPerturbLiteralJetMixedShear31 M h hP i J t
        (originalFirstPerturbLiteralJetMixedRightBilinear31 M h i j J n m t e c z) =
      originalFirstPerturbLiteralJetMixedRightBilinear31 M h i j J n m t e c
        (originalFirstPerturbLiteralJetMixedShear31 M h hP j J n z) := by
  let a := originalFirstPerturbLiteralJetMixedShearCoeff31 M h hP J
  let e₀ : 1 + (n - 1) = n := by omega
  let e₁ : (n - 1) + m = t - 1 := by omega
  let e₂ : 1 + (t - 1) = t := by omega
  let Sx := M.literalPolyJetPMul31 S h j false false J e₀ a z.2
  let R : M.literalPolyJetHomTerm31 S h j false J n →ₗ[RelativeJetRing k J]
      M.literalPolyJetHomTerm31 S h i false J t :=
    (M.literalPolyJetPMul31 S h i j false J e).flip c
  have hA : M.literalPolyJetPMul31 S h i false false J e₂ a
      (M.literalPolyJetPMul31 S h i j false J e₁ z.2 c) = R Sx :=
    (M.literalPolyJetPMul_assoc_rightDegree31 S h i j false false J e₀ e e₁ a z.2 c).symm
  have hF : R z.1 + M.literalPolyJetPMul31 S h i false false J e₂ a
      (M.literalPolyJetPMul31 S h i j false J e₁ z.2 c) = R (z.1 + Sx) :=
    (congrArg (fun w : M.literalPolyJetHomTerm31 S h i false J t => R z.1 + w) hA).trans
      (R.map_add z.1 Sx).symm
  simp only [originalFirstPerturbLiteralJetMixedShear_apply31,
    originalFirstPerturbLiteralJetMixedRightBilinear_eval31]
  exact Prod.ext hF rfl

#print axioms originalFirstPerturbLiteralJetMixedShear_right31
end HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family
