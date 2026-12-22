import HigherReconstruction.HHBarCharActualGeometricConeContext

/-! Name the actual modules, cochain carrier, and its closed first-cell
input separately from taking a primitive. -/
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

def actualAlgebraicGeometricBar :
    ModuleR (enveloped (incl ad) (incl_inj ad)).source :=
  (frame ad).bi.asModule (incl ad) (incl_inj ad)

def actualAlgebraicGeometricCone :
    ModuleR (enveloped (incl ad) (incl_inj ad)).source :=
  coneOf (actualAlgebraicGeometricAug ad hb)

def actualAlgebraicGeometricCochains :=
  maps (actualAlgebraicGeometricBar ad) (actualAlgebraicGeometricCone ad hb)

def actualAlgebraicGeometricFirstCellMap :
    Natural (actualAlgebraicGeometricBar ad) (actualAlgebraicGeometricCone ad hb) :=
  actualAlgebraicGeometricFirstCell ad hb

def actualAlgebraicGeometricFirstCellCycle :
    (actualAlgebraicGeometricCochains ad hb).X 0 :=
  closedMap (actualAlgebraicGeometricFirstCellMap ad hb)

theorem actualAlgebraicGeometricFirstCell_closed :
    (actualAlgebraicGeometricCochains ad hb).d 0
      (actualAlgebraicGeometricFirstCellCycle ad hb) = 0 :=
  closed_d (actualAlgebraicGeometricFirstCellMap ad hb)

theorem actualAlgebraicGeometricCone_acyclic :
    Acyclic ((actualAlgebraicGeometricCone ad hb).c ()) :=
  acyclic_cone ((actualAlgebraicGeometricAug ad hb).atObj ())
    ((actualAlgebraicGeometricAug_quasi ad hb) ())

#print axioms actualAlgebraicGeometricFirstCell_closed
#print axioms actualAlgebraicGeometricCone_acyclic
end HigherReconstruction.Characteristic.K.Axis.MatrixBar
