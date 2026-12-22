import HigherReconstruction.HHBarCharActualOriginalGeometricBeforeAugmentFirstLegFin0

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

/-- Substitute the middle input in its own fixed homogeneous class space.
There is no comparison resolution or chosen strict cycle in this lemma. -/
theorem actualOriginalBeforeAugmentClass_of_sameInput_fin0
    (W : Resolution (diagonalModule hb)) (m : ℤ) (z : HH hb W m)
    (u : actualOriginalBeforeAugmentInputH_fin0 hb W m)
    (h : actualOriginalBeforeAugmentInput_fin0 hb W m z = u) :
    actualOriginalBeforeAugmentClass_fin0 ad hb W m z =
      actualOriginalBeforeAugmentMiddle_fin0 ad hb W m u :=
  (actualOriginalBeforeAugmentClass_restrict_fin0 ad hb W m z).trans
    (congrArg (actualOriginalBeforeAugmentMiddle_fin0 ad hb W m) h)

#print axioms actualOriginalBeforeAugmentClass_of_sameInput_fin0
end HigherReconstruction.Characteristic.K.Axis.MatrixBar
