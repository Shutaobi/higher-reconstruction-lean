import HigherReconstruction.DiagonalSupportValue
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
namespace Concrete
open Family
open HigherReconstruction.Characteristic.Envelope (Twist)
open HigherReconstruction.Characteristic.Envelope.Twist (Perturb)
variable [CharZero k] (hb : Splits F b) (M : Omission T b) (t : k)
    {u v : End k I} {S : Finset I} (h : S ⊆ T)
    {a d : k → ordinary k I}
set_option maxRecDepth 4500


variable {M h} {Y Z : Twist (base M h)} (H : Perturb Y Z a d)
include H

theorem lower_comm : d t * (D b + Y.w t) = (D b + Y.w t) * d t := by
  obtain ⟨_,hd,_,dd,_,_,_,_,yd,_⟩ := H
  have c : D b * d t = d t * D b := at_closed M t h hd dd
  have g : Y.w t * d t = d t * Y.w t := congrFun yd t
  rw [mul_add,add_mul,c,g]

theorem raised_anti : (D b + Y.w t) * a t = -(a t * (D b + Y.w t)) := by
  obtain ⟨ha,_,da,_,_,_,_,ya,_,_⟩ := H
  have c : D b * a t = -(a t) * D b := at_closed M t h ha da
  have g : Y.w t * a t = -(a t * Y.w t) := congrFun ya t
  rw [mul_add,add_mul,c,g,Point.negmul,neg_add]

def shift : Cones.Perturb (atParam hb M t h Y).object where
  v := d t
  grade n x hx := by
    have z := degree_on_vectors _ _ (grade_value M t h H.2.1) n x hx
    rw [add_zero] at z
    exact z
  comm x := DFunLike.congr_fun (lower_comm t H) x
  a := a t
  raised := degree_on_vectors _ _ (grade_value M t h H.1)
  anti x := DFunLike.congr_fun (raised_anti t H) x
  exchange x := DFunLike.congr_fun
    (show d t * a t = a t * d t from congrFun H.2.2.2.2.2.2.1 t) x
  square_a x := DFunLike.congr_fun (show a t * a t = 0 from congrFun H.2.2.2.2.1 t) x
  square_v x := DFunLike.congr_fun (show d t * d t = 0 from congrFun H.2.2.2.2.2.1 t) x

#print axioms lower_comm
#print axioms shift
#check shift
end Concrete
end HigherReconstruction.Characteristic.K.Axis.MatrixBar
end
