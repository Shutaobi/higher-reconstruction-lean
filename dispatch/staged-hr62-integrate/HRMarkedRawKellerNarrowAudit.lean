import HigherReconstruction.DiagonalSelectedTwFlowHulls

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.Transfer.Marked
open PointRecovery PointRecovery.Morita HHPrimitive HHBarMap
open FormalDiagonalHessian Axis.MatrixBar.FirstJet Axis.Residual Axis.Residual.Small

variable {h I J I' J' : Type} [Field h] [CharZero h]
  [Fintype I] [DecidableEq I] [Fintype J]
  [Fintype I'] [DecidableEq I'] [Fintype J']
  {A : Split h I J} {v : I → P h I} {T : Finset I}
  {B : Split h I' J'} {w : I' → P h I'} {U : Finset I'}
  (a : Marked A v T) (b : Marked B w U)

set_option maxHeartbeats 3900000
set_option synthInstance.maxHeartbeats 230000
set_option maxRecDepth 9200

theorem audit_from_paths_raw_keller
    {M : Category.{0,0,1} h} {e t : M.Obj}
    (hc : M.dg.Pretriangulated) (idc : Table.Karoubi.closed M.dg)
    (p : COS.Zigzag (Assemble.dg (HExt.model v false)) (Assemble.dg (M.dg.atLabel e)))
    (q : COS.Zigzag (Assemble.dg (HExt.model w false)) (Assemble.dg (M.dg.atLabel t)))
    (et : M.dg.Hull e t) (te : M.dg.Hull t e)
    (sq : A.o.isSome = true ∨ B.o.isSome = true → ∃ x : h, x*x = -1)
    (P₀ : Hoch.Panels.{0,0,1} h)
    (ka : a.chart.RawKeller P₀) (kb : b.chart.RawKeller P₀) :
    HExt.Match v A.y A.w A.o w B.y B.w B.o := by
  obtain ⟨r⟩ := a.raw_route (M:=M) (e:=e) hc idc p
  obtain ⟨s⟩ := b.raw_route (M:=M) (e:=t) hc idc q
  let mid : Route (M.hull e) (M.hull t) := .forward (exchange et te)
  let route : Route a.chart.geometry b.chart.geometry := (r.trans mid).trans s.symm
  have z := a.chart.proposition25_keller b.chart a.blocks b.blocks a.normal b.normal route
    ka.keller kb.keller (P₀.large.trace route)
  exact from_corner a.layout b.layout (fun x => sq (.inl x)) (fun x => sq (.inr x))
    a.ad b.ad a.shape b.shape z

#print axioms audit_from_paths_raw_keller
end HigherReconstruction.Characteristic.K.HExt.Polar.Transfer.Marked
end
