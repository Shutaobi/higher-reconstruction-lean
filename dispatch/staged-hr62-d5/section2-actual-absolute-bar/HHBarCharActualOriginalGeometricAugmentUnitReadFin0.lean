import HigherReconstruction.HHBarCharActualGeometricAugmentNaturalComp
import HigherReconstruction.HHBarCharAbsoluteClassSource
import HigherReconstruction.HHBarCharActualGeometricConeContext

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


/-- The twice-restricted geometric resolution uses precisely the original
W, and its unit is obtained by first using the same named geometric augment. -/
theorem actualOriginalGeometricAugmentUnit_comp_fin0
    (R : Resolution (asL hb)) (U : Resolution ((dgAlpha hb).res R.J))
    (V : Resolution ((algebraicEnvelope ad).res U.J)) :
    ((algebraicEnvelope ad).resolved
      ((dgAlpha hb).resolved (DiagonalOrdinary.resolved hb R) U) V).unit =
      ((algebraicEnvelope ad).resolved (hochschildResolution hb R U) V).unit.comp
        (actualAlgebraicGeometricAug ad hb) := by
  dsimp only [DiagonalDGA.Morphism.resolved, DiagonalOrdinary.resolved,
    hochschildResolution, actualAlgebraicGeometricAug]
  exact DiagonalDGA.Morphism.actualAugResNat_twoStep_comp
    (dgAlpha hb) (algebraicEnvelope ad) (DiagonalOrdinary.augment hb) R.unit U.unit V.unit

#print axioms actualOriginalGeometricAugmentUnit_comp_fin0
end HigherReconstruction.Characteristic.K.Axis.MatrixBar
