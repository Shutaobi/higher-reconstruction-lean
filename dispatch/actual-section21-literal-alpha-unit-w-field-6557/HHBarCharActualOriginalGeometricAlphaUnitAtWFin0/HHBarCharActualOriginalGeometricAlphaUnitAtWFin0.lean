import HigherReconstruction.HHBarCharActualGeometricRhoAlphaEndpointsFin0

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
  {b : Fin n → P k (Fin n)}
  {F : P k (Fin n)} (hb : Splits F b)

/-- The alpha augmentation into the actual W.J. Its source is the
absolute geometric probe, so it is not the unaugmented unit W.unit. -/
def actualOriginalAlphaUnitAtW_fin0
    (R : Resolution (asL hb)) (U : Resolution ((dgAlpha hb).res R.J)) :
    Natural (actualOriginalAbsoluteProbe_fin0 hb) (hochschildResolution hb R U).J :=
  actualGeomRhoAlphaUnit_fin0 hb (DiagonalOrdinary.resolved hb R) U

theorem actualOriginalAlphaUnitAtW_read_fin0
    (R : Resolution (asL hb)) (U : Resolution ((dgAlpha hb).res R.J)) :
    actualOriginalAlphaUnitAtW_fin0 hb R U =
      ((dgAlpha hb).resolved (DiagonalOrdinary.resolved hb R) U).unit := rfl

#print axioms actualOriginalAlphaUnitAtW_fin0
#print axioms actualOriginalAlphaUnitAtW_read_fin0
end HigherReconstruction.Characteristic.K.Axis.MatrixBar
