import HigherReconstruction.HHBarCharActualGeometricRhoAlphaMiddleReadFin0

/-! Compose identical named middle paths of the actual first restriction. -/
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

variable (R : Resolution (actualOriginalCompletedProbe_fin0 hb))
  (U : Resolution ((dgAlpha hb).res R.J))

theorem actualGeomRhoAlphaH_read_fin0 (m : ℤ) (x : cycles (endComplex (embedPotential F)) m) :
    actualGeomRhoAlphaHMap_fin0 hb R U m (actualGeomRhoSourceH_fin0 hb R m x) =
      actualGeomRhoAlphaPostH_fin0 hb R U m x := by
  have hSource := actualGeomRhoSourceH_post_fin0 hb R m x
  have hLeft := congrArg (actualGeomRhoAlphaHMap_fin0 hb R U m) hSource
  have hRead := actualGeomRhoAlphaHMap_post_fin0 hb R U m (actualGeomRhoStrictH_fin0 hb m x)
  have hRight := actualGeomRhoAlphaPostH_explicit_fin0 hb R U m x
  have hTail := hRead.trans hRight
  exact hLeft.trans hTail

#print axioms actualGeomRhoAlphaH_read_fin0
end HigherReconstruction.Characteristic.K.Axis.MatrixBar
