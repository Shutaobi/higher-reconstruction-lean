import HigherReconstruction.HHBarCharBridge
import HigherReconstruction.DiagonalConeMapping
import HigherReconstruction.DiagonalTraceModule

/-! Apply the actual bar primitive to the first cell of the cone of
the geometric augmentation, with both original restrictions of scalars.
There is no replacement of the absolute class presentation here. -/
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

universe u v
variable {k : Type u} {I : Type v} [Field k] [Fintype I] [DecidableEq I] [CharZero k]
  {b : I → P k I} {T : Finset I} (ad : Adapted T b)
  {F : P k I} (hb : Splits F b)

abbrev actualAlgebraicGeometricAug :=
  (envelopeInclusion (incl ad) (incl_inj ad)).resNat
    ((dgAlpha hb).resNat (DiagonalOrdinary.augment hb))

theorem actualAlgebraicGeometricAug_quasi : (actualAlgebraicGeometricAug ad hb).QuasiIso :=
  (envelopeInclusion (incl ad) (incl_inj ad)).res_quasi
    ((dgAlpha hb).res_quasi (DiagonalOrdinary.augment_quasi hb))

abbrev actualAlgebraicGeometricFirstCell :=
  (Cells.fst (actualAlgebraicGeometricAug ad hb)).comp (restrictedAug ad hb)

theorem actualAlgebraicGeometricFirstCell_apply (q : ℤ)
    (x : (DiagonalBar.bar (source ad)).X q) :
    ((actualAlgebraicGeometricFirstCell ad hb).atObj ()).app q x =
      (((incl ad).f.comp (frame ad).beta).app q x,0) := by
  apply Prod.ext
  · exact restrictedAug_apply ad hb x
  · rfl

#print axioms actualAlgebraicGeometricAug_quasi
#print axioms actualAlgebraicGeometricFirstCell_apply
end HigherReconstruction.Characteristic.K.Axis.MatrixBar
