import HigherReconstruction.HHBarCharActualOriginalGeometricBeforeAugmentAlphaReadFin0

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

/-- Apply the very same typed middle map to the proved alpha-class equality.
This does not compare it to the separately named envelope H-map. -/
theorem actualOriginalBeforeAugmentClass_alphaPost_sameMap_fin0
    (R : Resolution (asL hb)) (U : Resolution ((dgAlpha hb).res R.J))
    (A : AbsoluteResult hb R U) (m : ℤ) (x : cycles (endComplex (embedPotential F)) m) :
    actualOriginalBeforeAugmentClass_fin0 ad hb (hochschildResolution hb R U) m
      (A.equiv m (cls (endComplex (embedPotential F)) m x)) =
    actualOriginalBeforeAugmentMiddle_fin0 ad hb (hochschildResolution hb R U) m
      (actualGeomRhoAlphaPostH_fin0 hb (DiagonalOrdinary.resolved hb R) U m x) := by
  let W := hochschildResolution hb R U
  let z : HH hb W m := A.equiv m (cls (endComplex (embedPotential F)) m x)
  let middle : actualOriginalBeforeAugmentInputH_fin0 hb W m →
      actualOriginalSameWRestrictedClass_fin0 ad hb W m :=
    actualOriginalBeforeAugmentMiddle_fin0 ad hb W m
  have h₀ := actualOriginalBeforeAugmentClass_restrict_fin0 ad hb W m z
  have hα := actualOriginalBeforeAugmentInput_alphaPost_fin0 hb R U A m x
  exact h₀.trans (congrArg middle hα)

#print axioms actualOriginalBeforeAugmentClass_alphaPost_sameMap_fin0
end HigherReconstruction.Characteristic.K.Axis.MatrixBar
