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

universe u v
variable {k : Type u} {I : Type v} [Field k] [Fintype I] [DecidableEq I] [CharZero k]
  {b : I → P k I} {T : Finset I} (ad : Adapted T b)
  {F : P k I} (hb : Splits F b)

theorem actualAlgebraicGeometricCochains_acyclic :
    Acyclic (actualAlgebraicGeometricCochains ad hb) :=
  DiagonalBar.actualWholeBarCochains_acyclic_of_acyclicTarget (k:=k) (I:=I) (b:=b)
    (frame ad) (incl ad) (incl_inj ad) (actualAlgebraicGeometricCone ad hb)
    (actualAlgebraicGeometricCone_acyclic ad hb)

theorem actualAlgebraicGeometricFirstCell_primitive :
    ∃ v : (actualAlgebraicGeometricCochains ad hb).X (-1),
      (actualAlgebraicGeometricCochains ad hb).d (-1) v =
        actualAlgebraicGeometricFirstCellCycle ad hb :=
  Acyclic.fillZero (actualAlgebraicGeometricCochains_acyclic ad hb)
    (actualAlgebraicGeometricFirstCellCycle ad hb)
    (actualAlgebraicGeometricFirstCell_closed ad hb)

#print axioms actualAlgebraicGeometricCochains_acyclic
#print axioms actualAlgebraicGeometricFirstCell_primitive
end HigherReconstruction.Characteristic.K.Axis.MatrixBar
