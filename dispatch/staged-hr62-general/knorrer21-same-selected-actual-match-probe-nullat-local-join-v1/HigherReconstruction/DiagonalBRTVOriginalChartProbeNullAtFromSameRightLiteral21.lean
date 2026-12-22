import HigherReconstruction.DiagonalBRTVOriginalChartLiteralMatchFromSameRightCarry21
import HigherReconstruction.DiagonalBRTVOriginalFoldNullAtFromLiteralMatch21

/-! Local handoff at the already selected pair (V,Z): cancel only
the same qR and transport along its actual literal Match. Neither the
chosen twist nor any of its witnesses is selected again here. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.Axis.MatrixBar.FirstJet.Chart
open FormalDiagonalHessian DiagonalMixed DiagonalOrdinary PointRecovery.Morita
open HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
universe u
variable {k I : Type u} [Field k] [Fintype I] [DecidableEq I]
variable {b : I → P k I} {T : Finset I}

theorem originalChartProbeNullAt_of_sameRightLiteralNullAt21 (C : Chart T b)
    (hc : Table.Karoubi.closed (free C.F).dg)
    {S : Category.{u,u,u+1} k} (qR : Route (originalChartLiteralPointHull21 C) S)
    (V : C.geometry.Obj) (Z : (originalChartLiteralPointHull21 C).Obj)
    (hE : (((originalChartLiteralHullEntryRoute21 C hc).trans qR).trans qR.symm).carries V Z)
    (hZ : PointRecovery.NullAt (Z2.castProbe Z.val)) : PointRecovery.NullAt V.val := by
  obtain ⟨m⟩ := originalChartLiteralEntry_match_of_sameRightCarry21 C hc qR V Z hE
  exact Z2.originalFoldNullAt_of_matchLiteralMark21 V.val Z.val m hZ

theorem originalChartProbeNullAt_of_sameRightLiteralSigned21 (C : Chart T b)
    (hc : Table.Karoubi.closed (free C.F).dg)
    {S : Category.{u,u,u+1} k} (qR : Route (originalChartLiteralPointHull21 C) S)
    (V : C.geometry.Obj) (Z : (originalChartLiteralPointHull21 C).Obj)
    (hE : (((originalChartLiteralHullEntryRoute21 C hc).trans qR).trans qR.symm).carries V Z)
    (hZ : ∀ i : I, (Z2.literal (algebraMap k (P k I)) C.F).dg.DegreeMinusOneBoundary21 Z.val
      ((Z2.literalNativeStrictScalar21 (algebraMap k (P k I)) C.F (MvPowerSeries.X i)).z Z.val).val) :
    PointRecovery.NullAt V.val := by
  obtain ⟨m⟩ := originalChartLiteralEntry_match_of_sameRightCarry21 C hc qR V Z hE
  exact Z2.originalFoldNativeCoordinateMinusOne_nullAt21 V.val (fun i =>
    Table.Strict.minusOneBoundary_of_match21
      (Z2.literalNativeStrictScalar21 (algebraMap k (P k I)) C.F (MvPowerSeries.X i))
      m.rev (hZ i))

#print axioms originalChartProbeNullAt_of_sameRightLiteralNullAt21
#print axioms originalChartProbeNullAt_of_sameRightLiteralSigned21
end HigherReconstruction.Characteristic.K.Axis.MatrixBar.FirstJet.Chart
end
