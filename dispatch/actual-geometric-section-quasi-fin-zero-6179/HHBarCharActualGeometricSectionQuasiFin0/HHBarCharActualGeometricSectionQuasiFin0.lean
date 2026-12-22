import HigherReconstruction.HHBarCharActualGeometricSectionUnitClassFin0

/-! The literal geometric section extracted from the first-cell homotopy
is objectwise quasi-isomorphic. Both augmentations and the homotopy are
the original ones; no replacement of J_geo is involved. -/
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

theorem actualAlgebraicGeometricSection_quasi_fin0 :
    (actualAlgebraicGeometricSectionSolution_fin0 ad hb).lift.QuasiIso := by
  intro X
  exact ((actualAlgebraicGeometricAug_quasi ad hb) X).cancel
    (((restrictedAug_quasi ad hb) X).of_homotopy
      ((actualAlgebraicGeometricSectionSolution_fin0 ad hb).homotopy X))

#print axioms actualAlgebraicGeometricSection_quasi_fin0
end HigherReconstruction.Characteristic.K.Axis.MatrixBar
