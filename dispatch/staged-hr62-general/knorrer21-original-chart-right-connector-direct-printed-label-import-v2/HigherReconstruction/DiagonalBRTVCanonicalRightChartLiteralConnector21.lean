import HigherReconstruction.DiagonalBRTVActualSYCanonicalConstructedProjectiveSupport31
import HigherReconstruction.DiagonalBRTVNativeAllKoszulLiteralPointFoldLiftMatch31
import HigherReconstruction.DiagonalEnhancementPull

/-! Connect the actual right chart and its printed literal Hull
through the same canonical residue support. A shared right chart
leg may cancel in the induced ordinary center map; this is not an
equality between the zigzag words or a Hochschild comparison. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Route
universe u v w
variable {k : Type u} [Field k] {C S T E D : Category.{u,v,w} k}

theorem center_read_via_same_ambient21
    (qL : Route C S) (p : Route S T) (qC : Route E T) (qR : Route D T)
    (z : D.dg.Center) :
    (qL.trans (p.trans qC.symm)).center ((qC.trans qR.symm).center z) =
      (qL.trans (p.trans qR.symm)).center z := by
  change qL.center (p.center (qC.center.symm (qC.center (qR.center.symm z)))) =
    qL.center (p.center (qR.center.symm z))
  rw [Equiv.symm_apply_apply]

#print axioms center_read_via_same_ambient21
end HigherReconstruction.PointRecovery.Morita.Route

namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open FormalDiagonalHessian DiagonalMixed PointRecovery.Morita
open Fibre
universe u w
variable {k J : Type u} [Field k] [CharZero k] [Fintype J] [DecidableEq J]
variable {D' : Type w} [Fintype D']
variable {R' : Type u} [CommRing R'] [Algebra k R'] [IsLocalRing R']
local notation "T₀" => actualSYReferenceSingularity31 k (R:=R')

abbrev actualRightChartPrintedHull21 {F : P k J} {b : J → P k J} (hb : Splits F b) :=
  (ordinary F).model.hull (nativeAllKoszulPrintedPointLabel31 hb)

abbrev actualRightChartPrintedHullPoint21 {F : P k J} {b : J → P k J} (hb : Splits F b) :
    (actualRightChartPrintedHull21 hb).Obj :=
  ⟨nativeAllKoszulPrintedPointLabel31 hb,Table.Hull.base⟩

theorem actualRightChartLiteralConnector21
    (B : Split k J D') (e' : R' ≃ₐ[k] Hyp B.potential) (nz' : B.potential ≠ 0)
    (M : ConstructedProjectiveQuartetInputs31 (F:=B.normalized.potential)
      (Source.presentation B e'))
    (qR : Route (actualRightChartPrintedHull21 B.normalized.chart.hb) (T₀).supported)
    (Y : (T₀).supported.Obj) (Z : (actualRightChartPrintedHull21 B.normalized.chart.hb).Obj)
    (hK : qR.carries (actualRightChartPrintedHullPoint21 B.normalized.chart.hb)
      (Singularity.supportedResidueLabel31 (T₀))) (hZ : qR.carries Z Y) :
    ∃ (qC : Route B.normalized.chart.geometry (T₀).supported) (V : B.normalized.chart.geometry.Obj),
      qC.carries V Y ∧
      (qC.trans qR.symm).carries B.normalized.chart.Kpoint
        (actualRightChartPrintedHullPoint21 B.normalized.chart.hb) ∧
      (qC.trans qR.symm).carries V Z := by
  obtain ⟨qC,hC⟩ := actualSYCanonicalConstructedProjectiveSupported_mark31 B e' nz' M
  obtain ⟨V,hV⟩ := qC.total.2 Y
  exact ⟨qC,V,hV,⟨Singularity.supportedResidueLabel31 (T₀),hC,hK⟩,⟨Y,hV,hZ⟩⟩

#print axioms actualRightChartPrintedHull21
#print axioms actualRightChartLiteralConnector21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
