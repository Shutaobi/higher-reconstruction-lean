import HigherReconstruction.HHBarCharPrismPrincipalJetComplex31
import HigherReconstruction.HHBarCharPolyQuasiJetConeModulo31
import HigherReconstruction.HHBarCharPrismLiteralRelativeJetRing

/-! The existing mapping cone of the original polynomial Hom inclusion,
reduced over the literal J_N = k[X]/(X^N), is acyclic on the same terms. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.Axis.Omission

open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
  CompletedDiagonalFormal CompletedDiagonalSpecialization DiagonalWeights DiagonalCurved
  DiagonalRect DiagonalExterior ExteriorFiniteBasis DiagonalMixed DiagonalScalar DiagonalTower
  DiagonalOrdinary DiagonalRight DiagonalPhi DiagonalTensor DiagonalDGA DiagonalComparison
  DiagonalClasses DiagonalEnd DiagonalResidue DiagonalAction CompletedMixedCoordinates
  CorrectedCycleLifts CompletedDiagonalCliffordMap CompletedDiagonalSymbol CompletedDiagonalEquiv
  EndDiagonalTwoSymbols CorrectedLiftProduct KoszulExteriorCone FormalCoordinateErasure
  FormalSeriesPartial DiagonalRegularCoefficients Polys DiagonalTriangle DiagonalBar.Prism

universe u v
variable {k : Type u} {I : Type v} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
  {b : I → P k I} {T : Finset I}

abbrev originalPolyIncludeConeLiteralJet31 (M : Omission T b) (i j : Bool) (N : ℕ) :
    Cochain (RelativeJetRing k N) :=
  principalScalarJetCochain31 (M.originalPolyIncludeCone31 i j) (_root_.Polynomial.X ^ N)

theorem includeP_literalJet_cone_exact31 (M : Omission T b) (i j : Bool) (N : ℕ)
    (n : ℤ) (x : (M.originalPolyIncludeConeLiteralJet31 i j N).X (n + 1))
    (hx : (M.originalPolyIncludeConeLiteralJet31 i j N).d (n + 1) x = 0) :
    ∃ a : (M.originalPolyIncludeConeLiteralJet31 i j N).X n,
      (M.originalPolyIncludeConeLiteralJet31 i j N).d n a = x :=
  principalScalarJetCochain_exact31 (M.originalPolyIncludeCone31 i j) (_root_.Polynomial.X ^ N)
    (M.includeP_cone_XPow_regular31 i j N)
    (mappingCone_everyCycleBoundary31 (M.includeP i j) (M.quasiP i j)) n x hx

#print axioms originalPolyIncludeConeLiteralJet31
#print axioms includeP_literalJet_cone_exact31
end HigherReconstruction.Characteristic.K.Axis.Omission
