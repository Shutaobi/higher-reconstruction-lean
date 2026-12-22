import HigherReconstruction.DiagonalBRTVActualSYReferenceBoundedRealization31
import HigherReconstruction.DiagonalBRTVChartMarkedResidueHull31
import HigherReconstruction.DiagonalBRTVPerfModel
import HigherReconstruction.DiagonalBRTVEligible
import HigherReconstruction.DiagonalBRTVReplete
import HigherReconstruction.DiagonalEnhancementPull

/-! Take the preimage of the independently printed right point
along the actual given unmarked Perf comparison. The same route
transports its entire ordinary center annihilator. This assertion
does not identify the resulting left object with the left point. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31

open FormalDiagonalHessian DiagonalMixed PointRecovery.Morita
open Axis.MatrixBar.FirstJet Fibre

universe u v w

private theorem givenPerf_rightYonedaPreimage21 {k : Type u} [Field k]
    {C D : Category.{u,v,w} k} (p : OnPerfect C D)
    (hc : C.dg.Pretriangulated ∧ Table.Karoubi.closed C.dg)
    (hd : D.dg.Pretriangulated ∧ Table.Karoubi.closed D.dg) (y : D.Obj) :
    ∃ x : C.Obj, p.equiv.carries (p.left.yoneda.obj x) (p.right.yoneda.obj y) ∧
      (p.descend hc hd).carries x y := by
  obtain ⟨U, hU⟩ := p.equiv.total.2 (p.right.yoneda.obj y)
  obtain ⟨x, ⟨m⟩⟩ := (p.left.collapse hc.1 hc.2).dense U
  have h : p.equiv.carries (p.left.yoneda.obj x) (p.right.yoneda.obj y) :=
    p.equiv.replete m.rev (Table.Match.refl _ _) hU
  exact ⟨x, h, p.carries hc hd h⟩

private theorem givenPerf_centerAnnihilator_image21 {k : Type u} [Field k]
    {C D : Category.{u,v,w} k} (r : Route C D) {x : C.Obj} {y : D.Obj}
    (h : r.carries x y) :
    r.center '' {z : D.dg.Center | z.val y = 0} = {c : C.dg.Center | c.val x = 0} := by
  ext c
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact (r.center_zero z h).2 hz
  · intro hc
    let z := r.center.symm c
    have he : r.center z = c := r.center.apply_symm_apply c
    have hx : (r.center z).val x = 0 := by
      rw [he]
      exact hc
    exact ⟨z, (r.center_zero z h).1 hx, he⟩

variable {k I J : Type u} [Field k] [CharZero k]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable {D : Type v} {D' : Type w} [Fintype D] [Fintype D']
variable {R R' : Type u} [CommRing R] [CommRing R'] [Algebra k R] [Algebra k R']
  [IsLocalRing R] [IsLocalRing R']

local notation "S₀" => actualSYReferenceSingularity31 k (R:=R)
local notation "T₀" => actualSYReferenceSingularity31 k (R:=R')

theorem actualGivenPerf_rightChartPointCenterAnnihilator21
    (A : Split k I D) (B : Split k J D')
    (e : R ≃ₐ[k] Hyp A.potential) (e' : R' ≃ₐ[k] Hyp B.potential)
    (nz : A.potential ≠ 0) (nz' : B.potential ≠ 0)
    (U : Singularity.Comparison A e (S₀)) (T : Singularity.Comparison B e' (T₀))
    (p : OnPerfect (S₀).supported (T₀).supported) :
    ∃ (qL : Route A.normalized.chart.geometry (S₀).supported)
      (qR : Route B.normalized.chart.geometry (T₀).supported)
      (X : (S₀).supported.Obj) (V : A.normalized.chart.geometry.Obj),
      let r := p.descend (U.eligible nz) (T.eligible nz')
      let G := qL.trans (r.trans qR.symm)
      let K := Singularity.supportedResidueLabel31 (T₀)
      qL.carries A.normalized.chart.Kpoint (Singularity.supportedResidueLabel31 (S₀)) ∧
      qR.carries B.normalized.chart.Kpoint K ∧ qL.carries V X ∧
      p.equiv.carries (p.left.yoneda.obj X) (p.right.yoneda.obj K) ∧
      G.carries V B.normalized.chart.Kpoint ∧
      G.center '' {z : B.normalized.chart.geometry.dg.Center | z.val B.normalized.chart.Kpoint = 0} =
        {c : A.normalized.chart.geometry.dg.Center | c.val V = 0} := by
  obtain ⟨qL, hL⟩ := U.restrict_carries_chart_point31 nz
  obtain ⟨qR, hR⟩ := T.restrict_carries_chart_point31 nz'
  let K := Singularity.supportedResidueLabel31 (T₀)
  let r := p.descend (U.eligible nz) (T.eligible nz')
  let G := qL.trans (r.trans qR.symm)
  obtain ⟨X, hPerf, hr⟩ := givenPerf_rightYonedaPreimage21 p (U.eligible nz) (T.eligible nz') K
  obtain ⟨V, hV⟩ := qL.total.2 X
  have hG : G.carries V B.normalized.chart.Kpoint := ⟨X, hV, K, hr, hR⟩
  exact ⟨qL, qR, X, V, hL, hR, hV, hPerf, hG, givenPerf_centerAnnihilator_image21 G hG⟩

#print axioms actualGivenPerf_rightChartPointCenterAnnihilator21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
