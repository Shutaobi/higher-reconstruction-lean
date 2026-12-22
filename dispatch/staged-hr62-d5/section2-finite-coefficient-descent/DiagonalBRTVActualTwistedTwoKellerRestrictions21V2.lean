import HigherReconstruction.DiagonalBRTVOriginalTwistedRouteFullHull21
import HigherReconstruction.DiagonalBRTVCanonicalRightChartLiteralConnector21
import HigherReconstruction.DiagonalBRTVGivenPerfNativeFixedTwoKellerRestrictions21

/-! The two literal full restrictions on the same printed right Hull
of the original twisted route. The input is its already selected Z and
carrying relation, not a second selection or a correspondence with
the untwisted Perf image. Keller remains a named input. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open FormalDiagonalHessian DiagonalMixed PointRecovery PointRecovery.Morita
open Axis.MatrixBar.FirstJet Fibre Table.Walk

universe u v w
variable {k I J : Type u} [Field k] [CharZero k]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {D : Type v} {D' : Type w} [Fintype D] [Fintype D']

theorem actualTwistedPrintedHull_nativeTwoKellerRestrictions21
    (A : Split k I D) (B : Split k J D') (W : Potential k A.normalized.T)
    (G : Route A.normalized.chart.geometry (actualRightChartPrintedHull21 B.normalized.chart.hb))
    (Z : (actualRightChartPrintedHull21 B.normalized.chart.hb).Obj)
    (hG : G.carries (Singularity.originalChartTwistLabel21 (A:=A) W) Z)
    (named : Hoch.LiteralKellerOrdinarySplitGeneration31.{u,u} k) :
    let H := actualRightChartPrintedHull21 B.normalized.chart.hb
    let K₁ := actualRightChartPrintedHullPoint21 B.normalized.chart.hb
    (∀ r : ℤ, Function.Bijective (_root_.HigherReconstruction.PointRecovery.Morita.Table.Walk.actualWalkPullH31
      (nativeKellerLiteralPointIn_total21 (C:=H) Z) r)) ∧
    (∀ r : ℤ, Function.Bijective (_root_.HigherReconstruction.PointRecovery.Morita.Table.Walk.actualWalkPullH31
      (nativeKellerLiteralPointIn_total21 (C:=H) K₁) r)) := by
  intro H K₁
  have hZ : ∀ X : H.Obj, H.dg.Hull Z X := Singularity.originalTwistRoute_fullHull21 A W G Z hG
  have hK : ∀ X : H.Obj, H.dg.Hull K₁ X := by
    intro X
    exact Table.Hull.generator (nativeAllKoszulPrintedPointLabel31 B.normalized.chart.hb) X
  exact
    ⟨fun r => named.toActual (nativeKellerLiteralPointIn21 (C:=H) Z)
      (nativeKellerLiteralPointIn_total21 (C:=H) Z) hZ r,
     fun r => named.toActual (nativeKellerLiteralPointIn21 (C:=H) K₁)
      (nativeKellerLiteralPointIn_total21 (C:=H) K₁) hK r⟩

#print axioms actualTwistedPrintedHull_nativeTwoKellerRestrictions21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
