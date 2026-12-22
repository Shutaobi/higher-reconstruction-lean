import HigherReconstruction.DiagonalBRTVOriginalChartRawEntryScalarCenter21
import HigherReconstruction.DiagonalBRTVChartMarkedResidueHull31
import HigherReconstruction.DiagonalBRTVNativeAllKoszulLiteralPointFoldLiftMatch31

/-! The actual raw chart entry is already a forward quasi-equivalence
before cutting by the printed generators. Use its unchanged Hom arrow
on the two full supported subcategories. -/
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

private theorem originalChartRawEntry_memLiteralHull21 (C : Chart T b)
    (hc : Table.Karoubi.closed (free C.F).dg) (X : C.geometry.Obj) :
    (ordinary C.F).model.dg.Hull (nativeAllKoszulPrintedPointLabel31 C.hb)
      ((Z2.framedLiteralEntry21 (algebraMap k (P k I)) C.F C.thick).obj X) := by
  let M := ordinary C.F
  let r := M.raw hc
  have hK : r.carries (PointRecovery.point C.hb) (nativeAllKoszulPrintedPointLabel31 C.hb) :=
    M.raw_at hc (PointRecovery.point C.hb)
  have hX : r.carries X.val
      ((Z2.framedLiteralEntry21 (algebraMap k (P k I)) C.F C.thick).obj X) :=
    M.raw_at hc X.val
  exact (r.hull_iff hK hX).mp (Slice.to_hull X.property)

def originalChartLiteralHullEntryQE21 (C : Chart T b)
    (hc : Table.Karoubi.closed (free C.F).dg) :
    QuasiEquivalence C.geometry (originalChartLiteralPointHull21 C) where
  obj X := ⟨(Z2.framedLiteralEntry21 (algebraMap k (P k I)) C.F C.thick).obj X,
    originalChartRawEntry_memLiteralHull21 C hc X⟩
  arrow := (Z2.framedLiteralEntry21 (algebraMap k (P k I)) C.F C.thick).arrow
  dense Y := by
    let M := ordinary C.F
    let r := M.raw hc
    have hK : r.carries (PointRecovery.point C.hb) (nativeAllKoszulPrintedPointLabel31 C.hb) :=
      M.raw_at hc (PointRecovery.point C.hb)
    obtain ⟨X,hX⟩ := r.total.2 Y.val
    let X₀ : C.geometry.Obj := ⟨X,Slice.from_hull ((r.hull_iff hK hX).mpr Y.property)⟩
    have hm : Nonempty (M.model.dg.Match (M.includeFree.obj X) Y.val) := hX
    obtain ⟨m⟩ := hm
    exact ⟨X₀,⟨⟨m.f,m.g,m.gf,m.fg⟩⟩⟩

def originalChartLiteralHullEntryRoute21 (C : Chart T b)
    (hc : Table.Karoubi.closed (free C.F).dg) :
    Route C.geometry (originalChartLiteralPointHull21 C) :=
  .forward (originalChartLiteralHullEntryQE21 C hc)

theorem originalChartLiteralHullEntry_carriesPoint21 [CharZero k] (C : Chart T b)
    (hc : Table.Karoubi.closed (free C.F).dg) :
    (originalChartLiteralHullEntryRoute21 C hc).carries C.Kpoint
      ⟨nativeAllKoszulPrintedPointLabel31 C.hb,Table.Hull.base⟩ :=
  ⟨Table.Match.refl _ _⟩

#print axioms originalChartRawEntry_memLiteralHull21
#print axioms originalChartLiteralHullEntryQE21
#print axioms originalChartLiteralHullEntry_carriesPoint21
end HigherReconstruction.Characteristic.K.Axis.MatrixBar.FirstJet.Chart
end
