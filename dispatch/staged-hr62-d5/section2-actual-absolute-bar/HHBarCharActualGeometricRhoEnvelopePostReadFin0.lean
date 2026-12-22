import HigherReconstruction.HHBarCharActualGeometricRhoEnvelopeMapsFin0

/-! Apply the existing native post-square to a neutral class. The two
H-maps use its exact unit and scalar restriction without a rewrite. -/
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

variable (V : Resolution ((envelopeInclusion (incl ad) (incl_inj ad)).res U.J))

theorem actualGeomRhoEnvelopeHMap_post_fin0 (m : ℤ)
    (z : H (maps (actualOriginalAbsoluteProbe_fin0 hb) (actualOriginalAbsoluteProbe_fin0 hb)) m) :
    actualGeomRhoEnvelopeHMap_fin0 ad hb R U V m
      (onH (postLinear (actualOriginalAbsoluteProbe_fin0 hb)
        (actualGeomRhoAlphaUnit_fin0 hb R U)) m z) =
    actualGeomRhoEnvelopePostHMap_fin0 ad hb R U V m
      (actualGeomRhoEnvelopeRestrictHMap_fin0 ad hb m z) := by
  unfold actualGeomRhoEnvelopeHMap_fin0 actualGeomRhoEnvelopePostHMap_fin0
    actualGeomRhoEnvelopeRestrictHMap_fin0
  exact actualGeomEnvelopeDerived_post_H_fin0 ad hb
    (Z := U.J) (actualGeomRhoAlphaUnit_fin0 hb R U) V m z

#print axioms actualGeomRhoEnvelopeHMap_post_fin0
end HigherReconstruction.Characteristic.K.Axis.MatrixBar
