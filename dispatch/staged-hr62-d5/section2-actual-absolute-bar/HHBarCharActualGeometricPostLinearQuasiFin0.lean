import HigherReconstruction.HHBarCharActualCovariantPostLinearQuasi
import HigherReconstruction.HHBarCharActualGeometricConeFirstCellFin0

/-! The literal restricted geometric augmentation, tested against the
original absolute finite-support bar in the Fin0 scope. The needed
acyclic complex is maps from this bar into this exact geometric cone. -/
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

theorem actualAlgebraicGeometricPostLinear_quasi_fin0 :
    Quasi (postLinear (actualAlgebraicGeometricBar ad) (actualAlgebraicGeometricAug ad hb)) :=
  actualPostLinear_quasi_of_covariantConeAcyclic (P:=actualAlgebraicGeometricBar ad)
    (actualAlgebraicGeometricAug ad hb) (actualAlgebraicGeometricCochains_acyclic_fin0 ad hb)

#print axioms actualAlgebraicGeometricPostLinear_quasi_fin0
end HigherReconstruction.Characteristic.K.Axis.MatrixBar
