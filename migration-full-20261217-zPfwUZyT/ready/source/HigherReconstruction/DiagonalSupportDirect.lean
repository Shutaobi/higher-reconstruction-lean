import HigherReconstruction.DiagonalSupportInduction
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


theorem at_zero (f : _root_.Polynomial k) : Made hb M t h f 0 := by
  refine ⟨Twist.empty _,?_,?_⟩
  · change (0 : k → ordinary k I) = sectionP f 0
    funext r
    rw [sectionP,map_zero,smul_zero]
    rfl
  · have e : atParam hb M t h (Twist.empty _) = Differential.standard hb := by
      apply same
      exact add_zero _
    rw [e]
    exact .start

theorem at_deform (ad : Adapted T b)
    (hu : u ∈ Point.E (omitted0 k T) 3) (gu : wt 1 u) :
    Cones.Generated (PointRecovery.point hb)
      (Differential.changed hb (deform ad hu gu) t).object := by
  let M := deform ad hu gu
  let h : T ⊆ T := Finset.Subset.refl T
  let f := (_root_.Polynomial.X : _root_.Polynomial k)
  have w := (every hb M t h f hu gu).2.2 0 (zero_mem _) (degree.zero _ _ _)
    (at_zero hb M t h f)
  rw [zero_add] at w
  obtain ⟨Y,hY,eY⟩ := w
  have e : atParam hb M t h Y = Differential.changed hb M t := by
    apply same
    change D b + Y.w t = D b + parameter I t • includeC k I u
    rw [hY,sectionP,show f.eval t = t by exact Polynomial.eval_X]
  rw [e] at eY
  exact eY

#print axioms at_zero
#print axioms at_deform
end Concrete
end HigherReconstruction.Characteristic.K.Axis.MatrixBar
end
