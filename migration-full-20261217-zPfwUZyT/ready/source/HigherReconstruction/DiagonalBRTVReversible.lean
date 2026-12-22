import HigherReconstruction.DiagonalBRTVReverse
import HigherReconstruction.DiagonalSupportChart
import HigherReconstruction.HHBarCharSpliceConclusion
noncomputable section
namespace HigherReconstruction.PointRecovery
open Characteristic.Upper DiagonalRight DiagonalTower DiagonalCurved DiagonalWeights
  FormalDiagonalHessian DiagonalEnriched DiagonalDGA DiagonalRect
universe u
variable {A : Type u} [CommRing A] {p : Periodic A} {M N U V : Probe A p}
set_option maxHeartbeats 450000
set_option synthInstance.maxHeartbeats 100000
namespace Cones


universe v
variable {k : Type v} [Field k] (φ : k →+* A)


variable {φ}

theorem Thick.trans (a : Thick φ M N) (b : Thick φ N U) : Thick φ M U := by
  induction b with
  | start => exact a
  | shift n _ h => exact .shift n h
  | extension e _ _ x y => exact .extension e x y
  | summand e _ h => exact .summand e h

variable (φ)
theorem coext (a : Generated M N) (b : Generated N M) :
    Thick φ M = Thick φ N := by
  funext U
  exact propext ⟨(b.thick φ).trans,(a.thick φ).trans⟩

#print axioms Thick.trans
#print axioms coext
end Cones
end HigherReconstruction.PointRecovery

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



theorem twist_thick (ad : Adapted T b)
    (hu : u ∈ Point.E (omitted0 k T) 3) (gu : wt 1 u) :
    Cones.Thick (algebraMap k (R k I)) (PointRecovery.point hb) =
    Cones.Thick (algebraMap k (R k I))
      (Differential.changed hb (deform ad hu gu) t).object :=
  Cones.coext _ (at_deform hb t ad hu gu) (reverse hb t ad hu gu)

#print axioms twist_thick
end Concrete

namespace FirstJet.Chart
variable [CharZero k] (C : Chart T b) (W : Potential k T)

theorem twist_generates :
    Cones.Generated (C.twist W) (PointRecovery.point C.hb) :=
  Concrete.reverse C.hb (-1) C.ad W.order W.weight

theorem same_thick :
    Cones.Thick (algebraMap k (R k I)) (C.twist W) = C.thick :=
  Cones.coext _ (C.twist_generates W) (C.twist_generated W)

#print axioms twist_generates
#print axioms same_thick
end FirstJet.Chart
end HigherReconstruction.Characteristic.K.Axis.MatrixBar
end
