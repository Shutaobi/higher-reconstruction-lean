import HigherReconstruction.DiagonalBRTVOriginalChartRawEntryScalarCenter21
import HigherReconstruction.DiagonalBRTVChartMarkedResidueHull31
import HigherReconstruction.DiagonalBRTVNativeAllKoszulLiteralPointFoldLiftMatch31
import HigherReconstruction.DiagonalBRTVForwardQuasiEquivFullCut21

/-! Take the full support cut of the exact original single forward
raw entry. Matching in the cut is the same two closed arrows and
their same degree-zero inverse relations, proved in the typed helper. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.Axis.MatrixBar.FirstJet.Chart
open FormalDiagonalHessian DiagonalMixed DiagonalOrdinary PointRecovery.Morita
open HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
universe u
variable {k I : Type u} [Field k] [Fintype I] [DecidableEq I]
variable {b : I → P k I} {T : Finset I}

abbrev originalChartLiteralPointHull21 (C : Chart T b) :=
  (ordinary C.F).model.hull (nativeAllKoszulPrintedPointLabel31 C.hb)

private def originalChartLiteralRawQE21 (C : Chart T b)
    (hc : Table.Karoubi.closed (free C.F).dg) :
    QuasiEquivalence (free C.F) (ordinary C.F).model :=
  Table.Karoubi.equivalence (ordinary C.F).includeFree hc (ordinary C.F).dense

private theorem originalChartRawEntry_supportedIff21 (C : Chart T b)
    (hc : Table.Karoubi.closed (free C.F).dg)
    (X : (free C.F).Obj) (Y : (ordinary C.F).model.Obj)
    (h : Nonempty ((ordinary C.F).model.dg.Match ((originalChartLiteralRawQE21 C hc).obj X) Y)) :
    C.thick X ↔ (ordinary C.F).model.dg.Hull (nativeAllKoszulPrintedPointLabel31 C.hb) Y := by
  let M := ordinary C.F
  let r := M.raw hc
  have hK : r.carries (PointRecovery.point C.hb) (nativeAllKoszulPrintedPointLabel31 C.hb) :=
    M.raw_at hc (PointRecovery.point C.hb)
  have hXY : r.carries X Y := h
  exact Iff.trans ⟨Slice.to_hull,Slice.from_hull⟩ (r.hull_iff hK hXY)

def originalChartLiteralHullEntryQE21 (C : Chart T b)
    (hc : Table.Karoubi.closed (free C.F).dg) :
    QuasiEquivalence C.geometry (originalChartLiteralPointHull21 C) :=
  QuasiEquivalence.fullCutQE21 (originalChartLiteralRawQE21 C hc) C.thick
    ((ordinary C.F).model.dg.Hull (nativeAllKoszulPrintedPointLabel31 C.hb))
    (originalChartRawEntry_supportedIff21 C hc)

def originalChartLiteralHullEntryRoute21 (C : Chart T b)
    (hc : Table.Karoubi.closed (free C.F).dg) :
    Route C.geometry (originalChartLiteralPointHull21 C) :=
  .forward (originalChartLiteralHullEntryQE21 C hc)

theorem originalChartLiteralHullEntry_carriesPoint21 [CharZero k] (C : Chart T b)
    (hc : Table.Karoubi.closed (free C.F).dg) :
    (originalChartLiteralHullEntryRoute21 C hc).carries C.Kpoint
      ⟨nativeAllKoszulPrintedPointLabel31 C.hb,Table.Hull.base⟩ := by
  let q := originalChartLiteralHullEntryQE21 C hc
  let K : (originalChartLiteralPointHull21 C).Obj :=
    ⟨nativeAllKoszulPrintedPointLabel31 C.hb,Table.Hull.base⟩
  change Nonempty ((originalChartLiteralPointHull21 C).dg.Match (q.obj C.Kpoint) K)
  have h : q.obj C.Kpoint = K := Subtype.ext rfl
  rw [h]
  exact ⟨Table.Match.refl _ _⟩

#print axioms originalChartRawEntry_supportedIff21
#print axioms originalChartLiteralHullEntryQE21
#print axioms originalChartLiteralHullEntry_carriesPoint21
end HigherReconstruction.Characteristic.K.Axis.MatrixBar.FirstJet.Chart
end
