import HigherReconstruction.DiagonalBRTVCubicWord
noncomputable section
namespace HigherReconstruction.Characteristic.K.Axis.MatrixBar
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization
open DiagonalWeights DiagonalCurved DiagonalRect DiagonalExterior ExteriorFiniteBasis
open DiagonalMixed DiagonalScalar DiagonalTower DiagonalOrdinary
open DiagonalRight DiagonalPhi DiagonalTensor DiagonalDGA DiagonalComparison
  DiagonalClasses DiagonalEnd DiagonalResidue DiagonalAction
open CompletedMixedCoordinates CorrectedCycleLifts CompletedDiagonalCliffordMap
open CompletedDiagonalSymbol CompletedDiagonalEquiv EndDiagonalTwoSymbols CorrectedLiftProduct
  KoszulExteriorCone DiagonalRegularCoefficients
open BarTriangular BarCoderivation BarDesuspension HHBarMap
open DiagonalBar (Frame)
universe u v
variable {k : Type u} {I : Type v} [Field k] [Fintype I] [DecidableEq I]
    {b : I → P k I} {T : Finset I} {F : P k I} {p q : ℤ}
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 125000
open FormalCoordinateErasure FormalSeriesPartial

open DiagonalPowerBoxes PointRecovery PointRecovery.Morita Hyper
open Characteristic.Upper (op Ar Endk)
open ExteriorCoordinates
open Polys
namespace CubicTest
variable {i j l : T}
set_option maxRecDepth 4500


theorem include_rise (i : I) :
    includeC k I (wedge (R:=Periodic k) (e k i)) = rise k i := by
  rw [includeC,change_wedge,rise]
  congr 1
  funext a
  by_cases h : a = i
  · subst a; simp [e]
  · simp [e,h]

theorem include_drop (i : I) (x : End k I) :
    Point.partialOp (e (P k I) i) (includeC k I x) =
    includeC k I (Point.partialOp (e k i) x) := by
  have p : includeC k I (parity x) = parity (includeC k I x) := change_parity _ _
  rw [Point.partialOp,Point.partialOp,delta_apply,delta_apply,map_sub,map_mul,map_mul,p,
    include_rise]

def twist (ad : Adapted T b) (i j l : T) : Omission T b :=
  deform ad (cubic (i:=i) (j:=j) (l:=l)) grade

variable (ad : Adapted T b)

theorem correction (h : i ≠ j) (a : i ≠ l) :
    (twist ad i j l).adjust 1 i.val = includeC k I (Q k j l) := by
  change parameter I (1:k) • Point.partialOp (e (P k I) i.val) (includeC k I (W k i j l)) = _
  rw [include_drop,drop h a,parameter,map_one,← AddMonoidAlgebra.one_def,one_smul]

theorem shifted (h : i ≠ j) (a : i ≠ l) :
    (twist ad i j l).df 1 1 (rise k i.val) =
      CompletedDiagonalOperators.scalar (coord k i.val) + includeC k I (Q k j l) := by
  rw [← correction ad h a]
  exact (twist ad i j l).W.on_wedge _ _

#print axioms include_drop
#print axioms correction
#print axioms shifted

end CubicTest
end HigherReconstruction.Characteristic.K.Axis.MatrixBar
end
