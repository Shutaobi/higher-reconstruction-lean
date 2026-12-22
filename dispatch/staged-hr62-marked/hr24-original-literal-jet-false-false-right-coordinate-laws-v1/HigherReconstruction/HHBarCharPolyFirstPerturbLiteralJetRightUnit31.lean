import HigherReconstruction.HHBarCharPolyJetMixedUnits31

/-! Right unit on the two literal false,false jet coordinates. These are the
same two products used by the original first-Perturb right action. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family

open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
  CompletedDiagonalFormal CompletedDiagonalSpecialization DiagonalWeights DiagonalCurved
  DiagonalRect DiagonalExterior ExteriorFiniteBasis DiagonalMixed DiagonalScalar DiagonalTower
  DiagonalOrdinary DiagonalRegularCoefficients DiagonalEnd

universe u v
variable {k : Type u} {I : Type v} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
  {b : I → P k I} {T S : Finset I}

theorem originalFirstPerturbLiteralJetRightPair_unit31 (M : Omission T b) (h : S ⊆ T)
    (J : ℕ) (n : ℤ)
    (z : M.literalPolyJetHomTerm31 S h false false J n ×
      M.literalPolyJetHomTerm31 S h false false J (n - 1)) :
    (M.literalPolyJetPMul31 S h false false false J (add_zero n)
        z.1 (M.literalPolyJetUnit31 S h false J),
      M.literalPolyJetPMul31 S h false false false J (add_zero (n - 1))
        z.2 (M.literalPolyJetUnit31 S h false J)) = z :=
  Prod.ext ((M.literalPolyJetPMul_unit31 S h false false J n z.1).2)
    ((M.literalPolyJetPMul_unit31 S h false false J (n - 1) z.2).2)

#print axioms originalFirstPerturbLiteralJetRightPair_unit31
end HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family
