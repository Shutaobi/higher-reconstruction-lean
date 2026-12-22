import HigherReconstruction.HHBarCharActualOriginalBarGeometricCharacteristicFin0
import HigherReconstruction.DiagonalNonlinearPotential

/-! Read the original characteristic at the manuscript origin, with the
same chosen splitting and adapted bar. No new choice of b or of hb. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.Axis.MatrixBar

open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization
open DiagonalWeights DiagonalCurved DiagonalRect DiagonalExterior ExteriorFiniteBasis
open DiagonalMixed DiagonalScalar DiagonalTower DiagonalOrdinary
open DiagonalRight DiagonalPhi DiagonalTensor DiagonalDGA DiagonalComparison
  DiagonalClasses DiagonalEnd DiagonalResidue DiagonalAction
open DiagonalEnriched DiagonalOrdinary.Biaction
open CompletedMixedCoordinates CorrectedCycleLifts CompletedDiagonalCliffordMap
open CompletedDiagonalSymbol CompletedDiagonalEquiv EndDiagonalTwoSymbols CorrectedLiftProduct
  KoszulExteriorCone
open DiagonalRegularCoefficients FormalCoordinateErasure FormalSeriesPartial
open BarTriangular BarCoderivation BarDesuspension HHBarMap

variable {k : Type} {n : ℕ} [Field k] [CharZero k]
  {b : Fin n → P k (Fin n)} {T : Finset (Fin n)} (ad : Adapted T b)
  {F : P k (Fin n)} (hb : Splits F b)

theorem actualOriginalBar_geometric_characteristic_origin_fin0
    (hF : F ∈ IsLocalRing.maximalIdeal (P k (Fin n)) ^ 2)
    (p : ℤ) (z : (source ad).bar.cycles p) :
    ∃ x : cycles (endComplex (embedPotential F)) (p+1),
      ∀ y : cycles ((probeH hb).c ()) 0, sendB hb 0 y = bUnit hb →
        cls (ordinaryK b) (p+1) (DiagonalOrdinary.value hb x y) =
          pointIso ad p ((source ad).bar.chi p ((source ad).bar.cls p z)) :=
  actualOriginalBar_geometric_characteristic_fin0 ad hb
    (DiagonalOrdinary.nonlinear_origin hF) p z

#print axioms actualOriginalBar_geometric_characteristic_origin_fin0
end HigherReconstruction.Characteristic.K.Axis.MatrixBar
