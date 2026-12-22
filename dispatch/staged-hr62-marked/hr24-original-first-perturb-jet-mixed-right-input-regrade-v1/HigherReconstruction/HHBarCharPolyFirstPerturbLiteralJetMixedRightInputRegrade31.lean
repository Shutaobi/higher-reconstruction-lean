import HigherReconstruction.HHBarCharPolyFirstPerturbLiteralJetMixedRegrade31

/-! Transport the second, not the first, input of the original left
multiplication. The fixed coefficient, coefficient label and output
degree are unchanged. This is the degree comparison for the shifted
argument of the original shear. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family

open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
  CompletedDiagonalFormal CompletedDiagonalSpecialization DiagonalWeights DiagonalCurved
  DiagonalRect DiagonalExterior ExteriorFiniteBasis DiagonalMixed DiagonalScalar DiagonalTower
  DiagonalOrdinary DiagonalRegularCoefficients DiagonalEnd
open HigherReconstruction.Characteristic.DiagonalBar.Prism

universe u v
variable {k : Type u} {I : Type v} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
  {b : I → P k I} {T S : Finset I}

theorem originalFirstPerturbLiteralJetMixedRegrade_pmul_rightInput31
    (M : Omission T b) (h : S ⊆ T) (i : Bool) (J : ℕ)
    {p q q' t : ℤ} (eq : q = q') (e : p + q = t) (e' : p + q' = t)
    (a : M.literalPolyJetHomTerm31 S h false false J p)
    (y : M.literalPolyJetHomTerm31 S h i false J q) :
    M.literalPolyJetPMul31 S h i false false J e a y =
      M.literalPolyJetPMul31 S h i false false J e' a
        (originalFirstPerturbLiteralJetMixedRegrade31 M h i J eq y) := by
  subst q'
  rfl

#print axioms originalFirstPerturbLiteralJetMixedRegrade_pmul_rightInput31
end HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family
