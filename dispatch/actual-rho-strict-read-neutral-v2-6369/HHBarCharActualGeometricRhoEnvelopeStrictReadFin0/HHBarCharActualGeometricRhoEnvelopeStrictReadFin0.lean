import HigherReconstruction.HHBarCharActualGeometricRhoEnvelopeMapsFin0

/-! The known strictly restricted original class. This source does not
depend on the proof of the neutral envelope square. -/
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

/-- Expose only the second restriction at a neutral absolute class. -/
private theorem actualGeomRhoEnvelopeRestrictHMap_apply_fin0 (m : ℤ)
    (z : H (maps (actualOriginalAbsoluteProbe_fin0 hb) (actualOriginalAbsoluteProbe_fin0 hb)) m) :
    actualGeomRhoEnvelopeRestrictHMap_fin0 ad hb m z =
      onH ((envelopeInclusion (incl ad) (incl_inj ad)).resMaps
        (actualOriginalAbsoluteProbe_fin0 hb) (actualOriginalAbsoluteProbe_fin0 hb)) m
        (reduceH (RingHom.id k) (maps (actualOriginalAbsoluteProbe_fin0 hb)
          (actualOriginalAbsoluteProbe_fin0 hb)) m z) :=
  rfl

theorem actualGeomRhoEnvelopeStrict_cls_fin0 (m : ℤ)
    (x : cycles (endComplex (embedPotential F)) m) :
    actualGeomRhoEnvelopeRestrictHMap_fin0 ad hb m (actualGeomRhoAlphaStrictH_fin0 hb m x) =
    cls (maps (actualAlgebraicGeometricRestrictedProbe ad hb)
      (actualAlgebraicGeometricRestrictedProbe ad hb)) m
        (actualAlgebraicGeometricRestrictedStrictCycle ad hb m x) := by
  rw [actualGeomRhoEnvelopeRestrictHMap_apply_fin0 ad hb m
    (actualGeomRhoAlphaStrictH_fin0 hb m x)]
  unfold actualGeomRhoAlphaStrictH_fin0 actualGeomRhoStrictH_fin0
  simp only [onH_cls, reduceH_cls, actualAlgebraicGeometricRestrictedStrictCycle]

#print axioms actualGeomRhoEnvelopeStrict_cls_fin0
end HigherReconstruction.Characteristic.K.Axis.MatrixBar
