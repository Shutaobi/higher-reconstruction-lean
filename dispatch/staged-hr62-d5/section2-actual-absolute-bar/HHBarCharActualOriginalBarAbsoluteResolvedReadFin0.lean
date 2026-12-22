import HigherReconstruction.HHBarCharAbsoluteClassSource
import HigherReconstruction.HHBarCharActualNativeResolvedClassRouteInjective

/-! Read the pre-existing bar-to-absolute class in exactly its named
resolution W and its existing restricted resolution, before evaluation. -/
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

abbrev actualOriginalBarResolvedTarget_fin0 (W : Resolution (diagonalModule hb)) :=
  (algebraicEnvelope ad).resolved W (algebraicRestrictedResolution ad hb W)

theorem actualOriginalBar_toAbsolute_resolved_route_fin0 (W : Resolution (diagonalModule hb))
    (p : ℤ) (z : (source ad).bar.cycles p) :
    (algebraicEnvelope ad).actualResolvedClassRoute W (algebraicRestrictedResolution ad hb W)
      (restrictedAug ad hb) (p+1)
        (algebraicToAbsolute ad hb W p ((source ad).bar.cls p z)) =
    onH (postLinear (algebraicBarSource ad) (actualOriginalBarResolvedTarget_fin0 ad hb W).unit)
      (p+1) (cls (algebraicHomComplex ad hb) (p+1) (algebraicCycleMap ad hb p z)) := by
  have h : algebraicToBimodule ad hb p ((source ad).bar.cls p z) =
      cls (algebraicHomComplex ad hb) (p+1) (algebraicCycleMap ad hb p z) :=
    (algebraicToBimodule_cls ad hb z).trans
      (congrArg (cls (algebraicHomComplex ad hb) (p+1)) (algebraicCycleMap_old ad hb z).symm)
  rw [algebraicToAbsolute,h]
  exact (algebraicEnvelope ad).actualResolvedClassRoute_sourceClass W
    (algebraicRestrictedResolution ad hb W) (restrictedAug ad hb)
    (envelopeInclusion_quasi (incl ad) (incl_inj ad) (incl_quasi ad)) (restrictedAug_quasi ad hb)
      (p+1) (cls (algebraicHomComplex ad hb) (p+1) (algebraicCycleMap ad hb p z))

#print axioms actualOriginalBar_toAbsolute_resolved_route_fin0
end HigherReconstruction.Characteristic.K.Axis.MatrixBar
