import HigherReconstruction.HHBarCharActualGeometricRhoAlphaEndpointsFin0

/-! The two central seams of the first restriction. Fold the strict class
before applying the H-map, and compare the two restrictions at a neutral
class with the H-map head fixed in the theorem type. -/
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

variable (R : Resolution (actualOriginalCompletedProbe_fin0 hb))
  (U : Resolution ((dgAlpha hb).res R.J))

theorem actualGeomRhoSourceH_post_fin0 (m : ℤ)
    (x : cycles (endComplex (embedPotential F)) m) :
    actualGeomRhoSourceH_fin0 hb R m x =
      onH (postLinear (actualOriginalCompletedProbe_fin0 hb) R.unit) m
        (actualGeomRhoStrictH_fin0 hb m x) := by
  unfold actualGeomRhoSourceH_fin0 actualGeomRhoStrictH_fin0
    actualOriginalCompletedProbe_fin0
  exact actualOriginalRho_post_cls_fin0 hb R m x

theorem actualGeomRhoAlphaHMap_post_fin0 (m : ℤ)
    (z : H (maps (actualOriginalCompletedProbe_fin0 hb) (actualOriginalCompletedProbe_fin0 hb)) m) :
    actualGeomRhoAlphaHMap_fin0 hb R U m
      (onH (postLinear (actualOriginalCompletedProbe_fin0 hb) R.unit) m z) =
    onH (postLinear (actualOriginalAbsoluteProbe_fin0 hb)
        (U.unit.comp ((dgAlpha hb).resNat R.unit))) m
      (onH ((dgAlpha hb).resMaps (actualOriginalCompletedProbe_fin0 hb)
          (actualOriginalCompletedProbe_fin0 hb)) m
        (reduceH (constantMap k (Fin n)) (maps (actualOriginalCompletedProbe_fin0 hb)
          (actualOriginalCompletedProbe_fin0 hb)) m z)) := by
  unfold actualGeomRhoAlphaHMap_fin0
  exact actualGeomAbsoluteDerived_post_H_fin0 hb R U m z

#print axioms actualGeomRhoSourceH_post_fin0
#print axioms actualGeomRhoAlphaHMap_post_fin0
end HigherReconstruction.Characteristic.K.Axis.MatrixBar
