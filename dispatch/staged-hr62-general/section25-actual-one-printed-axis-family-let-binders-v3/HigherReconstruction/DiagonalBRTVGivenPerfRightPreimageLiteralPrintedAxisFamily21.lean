import HigherReconstruction.DiagonalBRTVOriginalChartSameCarryLiteralRightAxisPrinted21
import HigherReconstruction.DiagonalBRTVGivenPerfRightChartPointPreimageGenerates21

/-! A single original unmarked Perf comparison supplies the same two
chart legs, left selected probe and right actual marked label for the
whole native axis family. This retains the original right literal
point even when the index set of axes is empty. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31

open FormalDiagonalHessian DiagonalMixed PointRecovery.Morita
open Axis.MatrixBar Axis.MatrixBar.FirstJet Fibre
open Table.Walk (Cycle)

universe u v w
variable {k I J : Type u} [Field k] [CharZero k]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable {D : Type v} {D' : Type w} [Fintype D] [Fintype D']
variable {R R' : Type u} [CommRing R] [CommRing R'] [Algebra k R] [Algebra k R']
  [IsLocalRing R] [IsLocalRing R']

local notation "S₀" => actualSYReferenceSingularity31 k (R:=R)
local notation "T₀" => actualSYReferenceSingularity31 k (R:=R')

theorem actualGivenPerf_rightPreimage_literalPrintedAxisFamily21
    (A : Split k I D) (B : Split k J D')
    (e : R ≃ₐ[k] Hyp A.potential) (e' : R' ≃ₐ[k] Hyp B.potential)
    (nz : A.potential ≠ 0) (nz' : B.potential ≠ 0)
    (U : Singularity.Comparison A e (S₀)) (T : Singularity.Comparison B e' (T₀))
    (p : OnPerfect (S₀).supported (T₀).supported) (H : Hoch.Uniform.{u,u} k) :
    let C := A.normalized.chart
    let C' := B.normalized.chart
    ∃ (qL : Route C.geometry (S₀).supported) (qR : Route C'.geometry (T₀).supported)
      (X : (S₀).supported.Obj) (V : C.geometry.Obj),
      let r := p.descend (U.eligible nz) (T.eligible nz')
      let E := Chart.originalChartLiteralHullEntryRoute21 C' (Source.splitClosed B)
      let q := E.symm.trans qR
      let G := qL.trans (r.trans qR.symm)
      let K := Singularity.supportedResidueLabel31 (T₀)
      ∃ hHull : C.geometry.dg.Hull V C.Kpoint,
        qL.carries C.Kpoint (Singularity.supportedResidueLabel31 (S₀)) ∧
        qR.carries C'.Kpoint K ∧ qL.carries V X ∧
        p.equiv.carries (p.left.yoneda.obj X) (p.right.yoneda.obj K) ∧
        G.carries V C'.Kpoint ∧
        q.carries ⟨nativeAllKoszulPrintedPointLabel31 C'.hb,Table.Hull.base⟩ K ∧
        let d₀ := (C.rawOf H).ordinary
        let d := d₀.via (C.atGenerator H.panels)
        let eV := Hoch.selectedLiteralFullAt21 C.geometry.dg V
        let heV := Hoch.selectedLiteralFullAt_total21 C.geometry.dg V
        let s := H.panels.across (C:=Hoch.solo (C.geometry.dg.atLabel V)) (D:=C.geometry) eV heV
        let hs := (C.actualSameChartKellerCuts_bij21 H V hHull).2
        ∀ i : J,
          let β := Chart.originalChartLiteralHullAxisBeta21 C' (Source.splitClosed B) q H i
          let x := (H.panels.large.trace G).result.op.run (-1) β
          (C'.rawOf H).keller.point.run.run (-1) β = Vector.z B.normalized.cols i ∧
          ∃ c : Cycle C.geometry.dg 0,
            (H.panels.large.atCat C.geometry).cls c = x ∧
            (fullSource A.normalized.cols).bar.cls (-1) (d₀.image C.wholeIn C.whole_total c) = d.run (-1) x ∧
            d.run (-1) ((s.run.inv hs).run (-1)
              ((H.panels.small.atCat (Hoch.solo (C.geometry.dg.atLabel V))).cls
                (Cycle.restrict heV c))) = d.run (-1) x ∧
            ∃ h : (C.geometry.dg.hom V V).X (-1),
              (C.geometry.dg.hom V V).d (-1) h = (c.jet.z V).val := by
  intro C C'
  obtain ⟨qL,qR,X,V,hL,hR,hV,hPerf,hG,_,hgen⟩ :=
    actualGivenPerf_rightChartPointPreimage_generates21 A B e e' nz nz' U T p
  let r := p.descend (U.eligible nz) (T.eligible nz')
  let K := Singularity.supportedResidueLabel31 (T₀)
  let E := Chart.originalChartLiteralHullEntryRoute21 C' (Source.splitClosed B)
  have hHull : C.geometry.dg.Hull V C.Kpoint := (hgen C.Kpoint).1
  have hE : E.carries C'.Kpoint ⟨nativeAllKoszulPrintedPointLabel31 C'.hb,Table.Hull.base⟩ :=
    Chart.originalChartLiteralHullEntry_carriesPoint21 C' (Source.splitClosed B)
  have hq : (E.symm.trans qR).carries ⟨nativeAllKoszulPrintedPointLabel31 C'.hb,Table.Hull.base⟩ K :=
    ⟨C'.Kpoint,hE,hR⟩
  refine ⟨qL,qR,X,V,hHull,hL,hR,hV,hPerf,hG,hq,?_⟩
  intro d₀ d eV heV s hs i
  exact (Chart.originalChartSameCarry_literalRightAxisPrintedFullValues21
    C C' (Source.splitClosed B) qL r qR V K hG hR hHull H i).2

#print axioms actualGivenPerf_rightPreimage_literalPrintedAxisFamily21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
