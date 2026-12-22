import HigherReconstruction.DiagonalBRTVChartSameTwistSupportRoute21
import HigherReconstruction.DiagonalBRTVRoof

/-! The original parameter -1 label generates the very original chart
Hull. Any *given* carrying relation for that label transfers this fact
to the same image object; it does not rechoose that object or identify
it with the untwisted image of the point. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.Axis.MatrixBar.FirstJet.Chart
open FormalDiagonalHessian DiagonalMixed PointRecovery PointRecovery.Morita

universe u v
variable {k : Type u} [Field k] [CharZero k] {I : Type v}
  [Fintype I] [DecidableEq I] {T : Finset I} {b : I → P k I}

theorem originalTwist_fullHull21 (C : Chart T b) (W : Potential k T) (X : C.geometry.Obj) :
    C.geometry.dg.Hull ⟨C.twist W,C.twist_in_thick W⟩ X :=
  Slice.framed_hull (Concrete.twist_thick C.hb (-1) C.ad W.order W.weight)
    (C.twist_in_thick W) X

#print axioms originalTwist_fullHull21
end HigherReconstruction.Characteristic.K.Axis.MatrixBar.FirstJet.Chart

namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
open FormalDiagonalHessian PointRecovery.Morita
open Axis.MatrixBar.FirstJet

universe u v
variable {k I : Type u} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
  {D : Type v} [Fintype D]

theorem originalTwistRoute_fullHull21 (A : Split k I D) (W : Potential k A.normalized.T)
    {H : Category.{u,u,u+1} k} (G : Route A.normalized.chart.geometry H)
    (Z : H.Obj) (hG : G.carries (originalChartTwistLabel21 (A:=A) W) Z) :
    ∀ Y : H.Obj, H.dg.Hull Z Y := by
  intro Y
  obtain ⟨X,hX⟩ := G.total.2 Y
  exact (G.hull_iff hG hX).mp
    (Chart.originalTwist_fullHull21 A.normalized.chart W X)

#print axioms originalTwistRoute_fullHull21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
end
