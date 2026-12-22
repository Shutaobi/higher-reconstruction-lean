import HigherReconstruction.HHBarCharPolyJetAssoc31

/-! The graded right action in the same literal false,false jet pair is
associative, with the shift carried only by the second-coordinate degrees. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family

open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
  CompletedDiagonalFormal CompletedDiagonalSpecialization DiagonalWeights DiagonalCurved
  DiagonalRect DiagonalExterior ExteriorFiniteBasis DiagonalMixed DiagonalScalar DiagonalTower
  DiagonalOrdinary DiagonalRegularCoefficients DiagonalEnd

universe u v
variable {k : Type u} {I : Type v} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
  {b : I → P k I} {T S : Finset I}

theorem originalFirstPerturbLiteralJetRightPair_assoc31 (M : Omission T b) (h : S ⊆ T)
    (J : ℕ) (n m l : ℤ)
    (z : M.literalPolyJetHomTerm31 S h false false J n ×
      M.literalPolyJetHomTerm31 S h false false J (n - 1))
    (c : M.literalPolyJetHomTerm31 S h false false J m)
    (d : M.literalPolyJetHomTerm31 S h false false J l) :
    (M.literalPolyJetPMul31 S h false false false J (rfl : (n + m) + l = n + m + l)
        (M.literalPolyJetPMul31 S h false false false J (rfl : n + m = n + m) z.1 c) d,
      M.literalPolyJetPMul31 S h false false false J
        (show (n + m - 1) + l = n + m + l - 1 by omega)
        (M.literalPolyJetPMul31 S h false false false J
          (show (n - 1) + m = n + m - 1 by omega) z.2 c) d) =
    (M.literalPolyJetPMul31 S h false false false J (show n + (m + l) = n + m + l by omega)
        z.1 (M.literalPolyJetPMul31 S h false false false J rfl c d),
      M.literalPolyJetPMul31 S h false false false J
        (show (n - 1) + (m + l) = n + m + l - 1 by omega)
        z.2 (M.literalPolyJetPMul31 S h false false false J rfl c d)) :=
  Prod.ext
    (M.literalPolyJetPMul_assoc31 S h false false false false J
      (rfl : n + m = n + m) (rfl : (n + m) + l = n + m + l) z.1 c d)
    (M.literalPolyJetPMul_assoc31 S h false false false false J
      (show (n - 1) + m = n + m - 1 by omega)
      (show (n + m - 1) + l = n + m + l - 1 by omega) z.2 c d)

#print axioms originalFirstPerturbLiteralJetRightPair_assoc31
end HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family
