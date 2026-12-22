import HigherReconstruction.HHBarCharActualOriginalGeometricBeforeAugmentFirstLegFin0
import HigherReconstruction.HHBarCharActualGeometricRhoEnvelopeMapsFin0
import HigherReconstruction.HHBarCharActualOriginalGeometricAugmentUnitReadFin0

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

/-- The two posts on the same strict restricted cycle differ only by
writing the unit of the same resolved augmented object as a composite. -/
theorem actualOriginalGeometric_rhoRestrictedPost_sameW_fin0
    (R : Resolution (asL hb)) (U : Resolution ((dgAlpha hb).res R.J))
    (m : ℤ) (x : cycles (endComplex (embedPotential F)) m) :
    actualOriginalRhoRestrictedPostClass_fin0 ad hb (DiagonalOrdinary.resolved hb R) U
      (algebraicRestrictedResolution ad hb (hochschildResolution hb R U)) m x =
    actualOriginalAugmentPostClass_fin0 ad hb (hochschildResolution hb R U) m x := by
  let W := hochschildResolution hb R U
  let V : Resolution ((algebraicEnvelope ad).res U.J) := algebraicRestrictedResolution ad hb W
  let RA := DiagonalOrdinary.resolved hb R
  let J := actualAlgebraicGeometricRestrictedProbe ad hb
  let u : H (maps J J) m := cls (maps J J) m
    (actualAlgebraicGeometricRestrictedStrictCycle ad hb m x)
  have hUnit :
      V.unit.comp ((algebraicEnvelope ad).resNat (actualGeomRhoAlphaUnit_fin0 hb RA U)) =
        ((algebraicEnvelope ad).resolved W V).unit.comp (actualAlgebraicGeometricAug ad hb) :=
    (actualGeomRhoEnvelopeUnit_resolved_fin0 ad hb RA U V).trans
      (actualOriginalGeometricAugmentUnit_comp_fin0 ad hb R U V)
  unfold actualOriginalRhoRestrictedPostClass_fin0 actualGeomRhoEnvelopePostHMap_fin0
    actualOriginalAugmentPostClass_fin0
  exact congrArg (fun η : Natural J V.J => onH (postLinear J η) m u) hUnit

#print axioms actualOriginalGeometric_rhoRestrictedPost_sameW_fin0
end HigherReconstruction.Characteristic.K.Axis.MatrixBar
