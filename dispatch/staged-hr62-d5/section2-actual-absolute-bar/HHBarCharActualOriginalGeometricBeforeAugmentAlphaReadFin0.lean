import HigherReconstruction.HHBarCharActualOriginalGeometricBeforeAugmentFirstLegFin0
import HigherReconstruction.HHBarCharActualNativeAbsoluteClassGeomRoute
import HigherReconstruction.HHBarCharActualGeometricRhoAlphaHFin0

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
  {b : Fin n → P k (Fin n)}
  {F : P k (Fin n)} (hb : Splits F b)

/-- Read the original class just after the first derived restriction,
on the same J of W. The strict representative is still the same x. -/
theorem actualOriginalBeforeAugmentInput_rho_fin0
    (R : Resolution (asL hb)) (U : Resolution ((dgAlpha hb).res R.J))
    (A : AbsoluteResult hb R U) (m : ℤ) (x : cycles (endComplex (embedPotential F)) m) :
    actualOriginalBeforeAugmentInput_fin0 hb (hochschildResolution hb R U) m
      (A.equiv m (cls (endComplex (embedPotential F)) m x)) =
    actualGeomRhoAlphaHMap_fin0 hb (DiagonalOrdinary.resolved hb R) U m
      (actualGeomRhoSourceH_fin0 hb (DiagonalOrdinary.resolved hb R) m x) := by
  unfold actualOriginalBeforeAugmentInput_fin0 actualGeomRhoAlphaHMap_fin0
    actualGeomRhoSourceH_fin0
  exact DiagonalOrdinary.actualAbsoluteClass_derived_geometric_route hb R U A m
    (cls (endComplex (embedPotential F)) m x)

theorem actualOriginalBeforeAugmentInput_alphaPost_fin0
    (R : Resolution (asL hb)) (U : Resolution ((dgAlpha hb).res R.J))
    (A : AbsoluteResult hb R U) (m : ℤ) (x : cycles (endComplex (embedPotential F)) m) :
    actualOriginalBeforeAugmentInput_fin0 hb (hochschildResolution hb R U) m
      (A.equiv m (cls (endComplex (embedPotential F)) m x)) =
    actualGeomRhoAlphaPostH_fin0 hb (DiagonalOrdinary.resolved hb R) U m x :=
  (actualOriginalBeforeAugmentInput_rho_fin0 hb R U A m x).trans
    (actualGeomRhoAlphaH_read_fin0 hb (DiagonalOrdinary.resolved hb R) U m x)

#print axioms actualOriginalBeforeAugmentInput_rho_fin0
#print axioms actualOriginalBeforeAugmentInput_alphaPost_fin0
end HigherReconstruction.Characteristic.K.Axis.MatrixBar
