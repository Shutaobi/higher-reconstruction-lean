import Mathlib.Data.Complex.Basic
import HigherReconstruction.HHBarCharActualGeometricConeFirstCellFin0

/-! The literal complex field and finite coordinate set of the frozen
absolute-character calculation. -/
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

variable {n : ℕ} {b : Fin n → P ℂ (Fin n)} {T : Finset (Fin n)} (ad : Adapted T b)
  {F : P ℂ (Fin n)} (hb : Splits F b)

theorem actualAlgebraicGeometricFirstCell_primitive_complexFin :
    ∃ v : (actualAlgebraicGeometricCochains ad hb).X (-1),
      (actualAlgebraicGeometricCochains ad hb).d (-1) v =
        actualAlgebraicGeometricFirstCellCycle ad hb :=
  actualAlgebraicGeometricFirstCell_primitive_fin0 ad hb

#print axioms actualAlgebraicGeometricFirstCell_primitive_complexFin
end HigherReconstruction.Characteristic.K.Axis.MatrixBar
