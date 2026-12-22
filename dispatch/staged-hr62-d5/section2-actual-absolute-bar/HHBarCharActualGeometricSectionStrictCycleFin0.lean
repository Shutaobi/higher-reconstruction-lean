import HigherReconstruction.HHBarCharActualGeometricRestrictedStrictCycle
import HigherReconstruction.HHBarCharActualGeometricSectionUnitClassFin0

/-! Precompose the supplied strict geometric endomorphism by the actual
bar-to-geometric section. This gives a cocycle and a literal read, not a
matching claim for an independently lifted bar cocycle. -/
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

def actualAlgebraicGeometricSectionStrictCycle_fin0 (m : ℤ)
    (x : cycles (endComplex (embedPotential F)) m) :
    cycles (maps (actualAlgebraicGeometricBar ad)
      (actualAlgebraicGeometricRestrictedProbe ad hb)) m :=
  onCycles (before (actualAlgebraicGeometricSectionSolution_fin0 ad hb).lift
    (actualAlgebraicGeometricRestrictedProbe ad hb)) m
    (actualAlgebraicGeometricRestrictedStrictCycle ad hb m x)

theorem actualAlgebraicGeometricSectionStrictCycle_testUnit_read_fin0 (m : ℤ)
    (x : cycles (endComplex (embedPotential F)) m) :
    (actualAlgebraicGeometricSectionStrictCycle_fin0 ad hb m x).val.val
      () 0 m ⟨add_zero m⟩ (testUnit ad).val =
    ((DiagonalComparison.strict (embed_split hb)).app m x.val).val
      () 0 m ⟨add_zero m⟩ (actualAlgebraicGeometricSectionTestUnit_fin0 ad hb).val := by
  calc
    _ = (actualAlgebraicGeometricRestrictedStrictCycle ad hb m x).val.val
        () 0 m ⟨add_zero m⟩ (actualAlgebraicGeometricSectionTestUnit_fin0 ad hb).val :=
      before_apply (actualAlgebraicGeometricSectionSolution_fin0 ad hb).lift
        (actualAlgebraicGeometricRestrictedProbe ad hb) m
        (actualAlgebraicGeometricRestrictedStrictCycle ad hb m x).val
        () (add_zero m) (testUnit ad).val
    _ = _ := actualAlgebraicGeometricRestrictedStrictCycle_read ad hb m 0 m x
      (add_zero m) (actualAlgebraicGeometricSectionTestUnit_fin0 ad hb).val

#print axioms actualAlgebraicGeometricSectionStrictCycle_testUnit_read_fin0
end HigherReconstruction.Characteristic.K.Axis.MatrixBar
