import HigherReconstruction.HHBarCharActualOriginalGeometricBeforeAugmentFirstLegFin0
import HigherReconstruction.HHBarCharActualGeometricRhoEnvelopeStrictReadFin0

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

/-- Use the post naturality square on the actual strict alpha class.
No equality of the two named middle H-maps is needed. -/
theorem actualOriginalBeforeAugmentMiddle_restrictedPost_fin0
    (R : Resolution (asL hb)) (U : Resolution ((dgAlpha hb).res R.J))
    (m : ℤ) (x : cycles (endComplex (embedPotential F)) m) :
    actualOriginalBeforeAugmentMiddle_fin0 ad hb (hochschildResolution hb R U) m
      (actualGeomRhoAlphaPostH_fin0 hb (DiagonalOrdinary.resolved hb R) U m x) =
    actualOriginalRhoRestrictedPostClass_fin0 ad hb (DiagonalOrdinary.resolved hb R) U
      (algebraicRestrictedResolution ad hb (hochschildResolution hb R U)) m x := by
  let RA := DiagonalOrdinary.resolved hb R
  let W := hochschildResolution hb R U
  let V : Resolution ((algebraicEnvelope ad).res W.J) := algebraicRestrictedResolution ad hb W
  have hPost :
      actualOriginalBeforeAugmentMiddle_fin0 ad hb W m
          (actualGeomRhoAlphaPostH_fin0 hb RA U m x) =
      actualGeomRhoEnvelopePostHMap_fin0 ad hb RA U V m
          (actualGeomRhoEnvelopeRestrictHMap_fin0 ad hb m (actualGeomRhoAlphaStrictH_fin0 hb m x)) := by
    unfold actualOriginalBeforeAugmentMiddle_fin0 actualGeomRhoAlphaPostH_fin0
      actualGeomRhoEnvelopePostHMap_fin0 actualGeomRhoEnvelopeRestrictHMap_fin0
    exact actualGeomEnvelopeDerived_post_H_fin0 ad hb (Z := W.J)
      (actualGeomRhoAlphaUnit_fin0 hb RA U) V m (actualGeomRhoAlphaStrictH_fin0 hb m x)
  have hCycle := congrArg (actualGeomRhoEnvelopePostHMap_fin0 ad hb RA U V m)
    (actualGeomRhoEnvelopeStrict_cls_fin0 ad hb m x)
  unfold actualOriginalRhoRestrictedPostClass_fin0
  exact hPost.trans hCycle

#print axioms actualOriginalBeforeAugmentMiddle_restrictedPost_fin0
end HigherReconstruction.Characteristic.K.Axis.MatrixBar
