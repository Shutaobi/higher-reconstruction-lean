import HigherReconstruction.HHBarCharActualGeometricRhoEnvelopeMapsFin0
import HigherReconstruction.HHBarCharActualGeometricRhoAlphaStrictCycleBridgeFin0

/-! Read the original strict class by joining its two native cycle steps. -/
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

theorem actualGeomRhoEnvelopeRestrictHMap_cls_fin0 (m : ℤ)
    (z : cycles (maps (actualOriginalAbsoluteProbe_fin0 hb) (actualOriginalAbsoluteProbe_fin0 hb)) m) :
    actualGeomRhoEnvelopeRestrictHMap_fin0 ad hb m
      (cls (maps (actualOriginalAbsoluteProbe_fin0 hb) (actualOriginalAbsoluteProbe_fin0 hb)) m z) =
    cls (maps (actualAlgebraicGeometricRestrictedProbe ad hb)
      (actualAlgebraicGeometricRestrictedProbe ad hb)) m
      (onCycles ((envelopeInclusion (incl ad) (incl_inj ad)).resMaps
         (actualOriginalAbsoluteProbe_fin0 hb) (actualOriginalAbsoluteProbe_fin0 hb)) m
        (DiagonalDGA.reduceCycle
          (D := maps (actualOriginalAbsoluteProbe_fin0 hb) (actualOriginalAbsoluteProbe_fin0 hb))
          (RingHom.id k) z)) := by
  unfold actualGeomRhoEnvelopeRestrictHMap_fin0
  exact actualGeomRhoSingleRestriction_cls (envelopeInclusion (incl ad) (incl_inj ad))
    (actualOriginalAbsoluteProbe_fin0 hb) m z

theorem actualGeomRhoEnvelopeStrict_cls_fin0 (m : ℤ)
    (x : cycles (endComplex (embedPotential F)) m) :
    actualGeomRhoEnvelopeRestrictHMap_fin0 ad hb m (actualGeomRhoAlphaStrictH_fin0 hb m x) =
    cls (maps (actualAlgebraicGeometricRestrictedProbe ad hb)
      (actualAlgebraicGeometricRestrictedProbe ad hb)) m
        (actualAlgebraicGeometricRestrictedStrictCycle ad hb m x) := by
  rw [actualGeomRhoAlphaStrictH_cls_fin0 hb m x,
    actualGeomRhoEnvelopeRestrictHMap_cls_fin0 ad hb m (actualGeomRhoAlphaStrictCycle_fin0 hb m x),
    actualGeomRhoEnvelopeStrictCycle_same_fin0 ad hb m x]

#print axioms actualGeomRhoEnvelopeRestrictHMap_cls_fin0
#print axioms actualGeomRhoEnvelopeStrict_cls_fin0
end HigherReconstruction.Characteristic.K.Axis.MatrixBar
