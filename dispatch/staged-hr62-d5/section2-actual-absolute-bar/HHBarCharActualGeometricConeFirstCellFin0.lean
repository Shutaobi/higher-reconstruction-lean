import HigherReconstruction.HHBarCharActualGeometricConeClosedInput
import HigherReconstruction.HHBarCharBiActualWholeBarAcyclic
import HigherReconstruction.DiagonalOrthogonalLift

/-! Apply the original bar primitive to the named closed first cell of
the restricted geometric cone. -/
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

theorem actualAlgebraicGeometricCochains_acyclic_fin0 :
    Acyclic (actualAlgebraicGeometricCochains ad hb) :=
  DiagonalBar.actualWholeBarCochains_acyclic_of_acyclicTarget (k:=k) (I:=Fin n) (b:=b)
    (frame ad) (incl ad) (incl_inj ad) (actualAlgebraicGeometricCone ad hb)
    (actualAlgebraicGeometricCone_acyclic ad hb)

theorem actualAlgebraicGeometricFirstCell_primitive_fin0 :
    ∃ v : (actualAlgebraicGeometricCochains ad hb).X (-1),
      (actualAlgebraicGeometricCochains ad hb).d (-1) v =
        actualAlgebraicGeometricFirstCellCycle ad hb :=
  Acyclic.fillZero (actualAlgebraicGeometricCochains_acyclic_fin0 ad hb)
    (actualAlgebraicGeometricFirstCellCycle ad hb)
    (actualAlgebraicGeometricFirstCell_closed ad hb)

#print axioms actualAlgebraicGeometricCochains_acyclic_fin0
#print axioms actualAlgebraicGeometricFirstCell_primitive_fin0
end HigherReconstruction.Characteristic.K.Axis.MatrixBar
