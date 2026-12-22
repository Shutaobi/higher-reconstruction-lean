import HigherReconstruction.DiagonalBRTVTwist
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


def W (k : Type*) [Field k] (i j l : T) : End k I := part [i,j,l] (-1) 1
def Q (k : Type*) [Field k] (j l : T) : End k I := part [j,l] (-1) 1

omit [Fintype I] [DecidableEq I] in
theorem cubic : W k i j l ∈ Point.E (omitted0 k T) 3 :=
  O.part_member [i,j,l] (-1) 1

theorem grade : wt 1 (W k i j l) := part_wt [i,j,l] (-1) 1

theorem lowest : wt 0 (Q k j l) := part_wt [j,l] (-1) 1

omit [Fintype I] in
theorem value (i j : T) :
    omitted0 k T j (e k i.val) = if i = j then 1 else 0 := by
  change (Pi.single i.val 1 : I → Periodic k) j.val = _
  by_cases h : i = j
  · subst i; rw [Pi.single_eq_same,if_pos rfl]
  · rw [Pi.single_eq_of_ne (fun e => h (Subtype.ext e.symm)),if_neg h]

omit [Fintype I] in
theorem drop (h : i ≠ j) (a : i ≠ l) :
    Point.partialOp (e k i.val) (W k i j l) = Q k j l := by
  rw [W,Q,part,part,map_smul,Point.partial_cons,value,if_pos rfl,one_smul,
    Point.partial_cons,value,if_neg h,zero_smul,Point.partial_cons,value,if_neg a,zero_smul,
    Point.mono_nil,Point.partial_one,mul_zero,sub_zero,mul_zero,sub_zero,mul_zero,sub_zero]

omit [Fintype I] in
theorem nonzero (h : j ≠ l) : Q k j l ≠ 0 := by
  intro z
  have a := congrArg (Point.partialOp (e k j.val)) z
  rw [Q,part,map_smul,Point.partial_cons,value,if_pos rfl,one_smul, Point.partial_cons,value,
    if_neg h,zero_smul,Point.mono_nil,Point.partial_one,mul_zero,sub_zero,mul_zero,sub_zero,
    map_zero] at a
  have b := congrArg (Point.partialOp (e k l.val)) a
  rw [map_smul,Point.partial_cons,value,if_pos rfl,one_smul,Point.mono_nil,Point.partial_one,
    mul_zero,sub_zero,map_zero] at b
  have c := congrArg (fun x : End k I => (AddMonoidAlgebra.single 1 1 : Periodic k) • x) b
  dsimp only at c
  rw [smul_smul,AddMonoidAlgebra.single_mul_single,one_mul,add_neg_cancel,
    ← AddMonoidAlgebra.one_def,one_smul,smul_zero] at c
  exact one_ne_zero c

#print axioms drop
#print axioms nonzero

end CubicTest
end HigherReconstruction.Characteristic.K.Axis.MatrixBar
end
