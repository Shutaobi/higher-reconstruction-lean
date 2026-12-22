import HigherReconstruction.HHBarCharActualOriginalGeometricBeforeAugmentFirstLegFin0
import HigherReconstruction.HHBarCharActualGeometricDerivedPostLegsFin0
import HigherReconstruction.HHBarCharActualGeometricRhoEnvelopeMapsFin0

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

/-- Postcomposition with one given natural map into W.J commutes with
the literal middle restriction at W. No comparison resolution is chosen. -/
theorem actualOriginalBeforeAugmentMiddle_post_of_unit_fin0
    (W : Resolution (diagonalModule hb))
    (j : Natural (actualOriginalAbsoluteProbe_fin0 hb) W.J) (m : ℤ)
    (u : H (maps (actualOriginalAbsoluteProbe_fin0 hb) (actualOriginalAbsoluteProbe_fin0 hb)) m) :
    actualOriginalBeforeAugmentMiddle_fin0 ad hb W m
      (onH (postLinear (actualOriginalAbsoluteProbe_fin0 hb) j) m u) =
    onH (postLinear (actualAlgebraicGeometricRestrictedProbe ad hb)
      ((algebraicRestrictedResolution ad hb W).unit.comp ((algebraicEnvelope ad).resNat j))) m
      (actualGeomRhoEnvelopeRestrictHMap_fin0 ad hb m u) := by
  unfold actualOriginalBeforeAugmentMiddle_fin0 actualGeomRhoEnvelopeRestrictHMap_fin0
  exact actualGeomEnvelopeDerived_post_H_fin0 ad hb (Z := W.J) j
    (algebraicRestrictedResolution ad hb W) m u

#print axioms actualOriginalBeforeAugmentMiddle_post_of_unit_fin0
end HigherReconstruction.Characteristic.K.Axis.MatrixBar
