import HigherReconstruction.HHBarCharActualGeometricAuxiliaryCycleReadsFin0
import HigherReconstruction.HHBarCharActualGeometricSectionStrictCycleFin0

/-! The resolved geometric route and the literal strict-before-section
route agree on each native degree slot of the same bar cochain. -/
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

theorem actualGeometricAuxiliarySection_square_fin0 (h : Nonlinear (embedPotential F))
    (m : ℤ) (x : cycles (endComplex (embedPotential F)) m) :
    (postLinear (actualAlgebraicGeometricBar ad)
      (actualGeometricAuxResolvedProbe_fin0 ad hb h).unit).app m
        (actualAlgebraicGeometricSectionStrictCycle_fin0 ad hb m x).val =
    (before (actualAlgebraicGeometricSectionSolution_fin0 ad hb).lift
      (actualGeometricAuxResolvedProbe_fin0 ad hb h).J).app m
        (actualGeometricAuxEnvelopeCycle_fin0 ad hb h m x).val := by
  apply graded_ext
  intro X q t e z
  cases X
  let s := (actualAlgebraicGeometricSectionSolution_fin0 ad hb).lift
  let J := actualAlgebraicGeometricRestrictedProbe ad hb
  let y := (s.atObj ()).app q z
  have hs :
      (actualAlgebraicGeometricSectionStrictCycle_fin0 ad hb m x).val.val () q t ⟨e⟩ z =
      (actualAlgebraicGeometricRestrictedStrictCycle ad hb m x).val.val () q t ⟨e⟩ y :=
    before_apply s J m (actualAlgebraicGeometricRestrictedStrictCycle ad hb m x).val () e z
  calc
    _ = (actualGeometricAuxEnvelopeCycle_fin0 ad hb h m x).val.val () q t ⟨e⟩ y := by
      rw [actualPostLinear_eval, hs, actualGeometricAuxResolvedProbe_unit_read_fin0,
        actualAlgebraicGeometricRestrictedStrictCycle_read,
        actualGeometricAuxEnvelopeCycle_eval_fin0,
        actualGeometricAuxAbsoluteCycle_eval_fin0, actualGeometricAuxCompletedCycle_eval_fin0]
    _ = _ := (before_apply s (actualGeometricAuxResolvedProbe_fin0 ad hb h).J m
      (actualGeometricAuxEnvelopeCycle_fin0 ad hb h m x).val () e z).symm

#print axioms actualGeometricAuxiliarySection_square_fin0
end HigherReconstruction.Characteristic.K.Axis.MatrixBar
