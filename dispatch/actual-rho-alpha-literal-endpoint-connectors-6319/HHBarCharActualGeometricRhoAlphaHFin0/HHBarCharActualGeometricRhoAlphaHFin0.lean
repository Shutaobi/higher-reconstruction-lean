import HigherReconstruction.HHBarCharActualGeometricRhoAlphaEndpointsFin0

/-! Compose the accepted first restriction on the exact two endpoint
equations. Neither end of the final proof uses implicit wrapper conversion. -/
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
  have hx := actualGeomRhoSourceH_explicit_fin0 hb R m x
  have hR := actualOriginalRho_post_cls_fin0 hb R m x
  have hLeft := congrArg (actualGeomRhoAlphaHMap_fin0 hb R U m) (hx.trans hR)
  have hRead := actualGeomAbsoluteDerived_post_H_fin0 hb R U m (actualGeomRhoStrictH_fin0 hb m x)
  have hRight := actualGeomRhoAlphaPostH_explicit_fin0 hb R U m x
  exact hLeft.trans (hRead.trans hRight)

#print axioms actualGeomRhoAlphaH_read_fin0
end HigherReconstruction.Characteristic.K.Axis.MatrixBar
