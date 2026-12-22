import HigherReconstruction.HHBarCharPrismLiteralRelativeJetTensor
import HigherReconstruction.HHBarCharSpliceConclusion
import HigherReconstruction.HHBarCharActualNil

/-! Reduce the exact original cubic-prism exponential to the literal
quotient k[X]/(X^N). This is about the original point cohomology classes
in its scalar tensor, not an identification with relative Hochschild
cohomology of a base-changed category. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family

open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
  CompletedDiagonalFormal CompletedDiagonalSpecialization DiagonalWeights DiagonalCurved
  DiagonalRect DiagonalExterior ExteriorFiniteBasis DiagonalMixed DiagonalScalar DiagonalTower
  DiagonalOrdinary DiagonalRight DiagonalPhi DiagonalTensor DiagonalDGA DiagonalComparison
  DiagonalClasses DiagonalEnd DiagonalResidue DiagonalAction CompletedMixedCoordinates
  CorrectedCycleLifts CompletedDiagonalCliffordMap CompletedDiagonalSymbol CompletedDiagonalEquiv
  EndDiagonalTwoSymbols CorrectedLiftProduct KoszulExteriorCone FormalCoordinateErasure
  FormalSeriesPartial DiagonalRegularCoefficients BarTriangular BarCoderivation
  BarDesuspension HHBarMap DiagonalBar.Prism

universe u v
variable {k : Type u} {I : Type v} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
  {b : I → P k I} {T : Finset I} {u₀ : End k I} {p : ℤ}
  (ad : Adapted T b) (hu : u₀ ∈ Point.E (omitted0 k T) 3) (gu : wt 1 u₀)

theorem literalRelativeJet_cubic_extension31 (N : ℕ) (x : (source ad).bar.HH p) :
    ∃ z : DiagonalBar.Prism.Relative (twistOdd ad hu gu) p,
      Extends z x ∧
      (∀ t : k, (source ad).bar.cls p (fiber z false t) = x) ∧
      relativeJetPolynomialReduce k N ((source ad).bar.H p) (polynomial z true) =
        relativeJetPolynomialReduce k N ((source ad).bar.H p)
          ((source ad).bar.exponential (O.cubic_expires ad hu gu) x) := by
  obtain ⟨z, hz, hzero⟩ := extension24 ad hu gu x
  refine ⟨z, hz, hzero, ?_⟩
  exact congrArg (relativeJetPolynomialReduce k N ((source ad).bar.H p))
    (polynomial_exp z (frame ad).unit hz (O.cubic_expires ad hu gu))

#print axioms literalRelativeJet_cubic_extension31
end HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family
