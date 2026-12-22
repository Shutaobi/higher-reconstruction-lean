import HigherReconstruction.HHBarCharActualOriginalGeometricBeforeAugmentAlphaReadFin0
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

/-- The envelope restriction uses exactly V chosen from the original W. -/
theorem actualOriginalBeforeAugmentMiddle_envelope_fin0
    (R : Resolution (asL hb)) (U : Resolution ((dgAlpha hb).res R.J)) (m : ℤ)
    (z : actualOriginalBeforeAugmentInputH_fin0 hb (hochschildResolution hb R U) m) :
    actualOriginalBeforeAugmentMiddle_fin0 ad hb (hochschildResolution hb R U) m z =
    actualGeomRhoEnvelopeHMap_fin0 ad hb (DiagonalOrdinary.resolved hb R) U
      (algebraicRestrictedResolution ad hb (hochschildResolution hb R U)) m z := by
  dsimp only [actualOriginalBeforeAugmentMiddle_fin0, actualGeomRhoEnvelopeHMap_fin0,
    algebraicEnvelope, actualOriginalAbsoluteProbe_fin0, actualOriginalCompletedProbe_fin0,
    hochschildResolution, DiagonalDGA.Morphism.resolved]

theorem actualOriginalBeforeAugmentMiddle_alphaPost_fin0
    (R : Resolution (asL hb)) (U : Resolution ((dgAlpha hb).res R.J))
    (A : AbsoluteResult hb R U) (m : ℤ) (x : cycles (endComplex (embedPotential F)) m) :
    actualOriginalBeforeAugmentMiddle_fin0 ad hb (hochschildResolution hb R U) m
      (actualOriginalBeforeAugmentInput_fin0 hb (hochschildResolution hb R U) m
        (A.equiv m (cls (endComplex (embedPotential F)) m x))) =
    actualGeomRhoEnvelopeHMap_fin0 ad hb (DiagonalOrdinary.resolved hb R) U
      (algebraicRestrictedResolution ad hb (hochschildResolution hb R U)) m
      (actualGeomRhoAlphaPostH_fin0 hb (DiagonalOrdinary.resolved hb R) U m x) := by
  have h := actualOriginalBeforeAugmentInput_alphaPost_fin0 hb R U A m x
  have hMiddle := congrArg
    (actualOriginalBeforeAugmentMiddle_fin0 ad hb (hochschildResolution hb R U) m) h
  exact hMiddle.trans (actualOriginalBeforeAugmentMiddle_envelope_fin0 ad hb R U m
    (actualGeomRhoAlphaPostH_fin0 hb (DiagonalOrdinary.resolved hb R) U m x))

#print axioms actualOriginalBeforeAugmentMiddle_envelope_fin0
#print axioms actualOriginalBeforeAugmentMiddle_alphaPost_fin0
end HigherReconstruction.Characteristic.K.Axis.MatrixBar
