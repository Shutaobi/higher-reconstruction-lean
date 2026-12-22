import HigherReconstruction.DiagonalSelectedTwOriginalRegular
import HigherReconstruction.DiagonalSelectedTwFlowColumns
/-! # A marked raw roof on the actual transported Koszul chart
There is no geometric singularity-category input on the comparison
field. The path from the fixed full Koszul endomorphisms to the chosen
object is on the exact given columns. First identify the pointed hull
in finite matrix factorizations. Only then pass to the framed chart.
-/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.Transfer
open PointRecovery PointRecovery.Morita HHPrimitive HHBarMap
open FormalDiagonalHessian Axis.MatrixBar.FirstJet
open BRTV
variable {h I J : Type} [Field h] [Fintype I] [DecidableEq I] [Fintype J]
  {M : Category.{0,0,1} h} {e : M.Obj}
  {A : Split h I J} {v : I → P h I} {T : Finset I}
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 230000
set_option maxRecDepth 8800

namespace Marked
variable (a : Marked A v T)
  (hc : M.dg.Pretriangulated) (idc : Table.Karoubi.closed M.dg)
  (p : COS.Zigzag (Assemble.dg (HExt.model v false)) (Assemble.dg (M.dg.atLabel e)))

abbrev frame := (BRTV.free A.potential).hull (point a.split)
def framedPoint : a.frame.Obj := ⟨point a.split,.base⟩

include p in
theorem folded :
    Nonempty (COS.Zigzag (Assemble.dg (a.frame.dg.atLabel a.framedPoint))
      (Assemble.dg ((M.hull e).dg.atLabel ⟨e,.base⟩))) :=
  ⟨(Assemble.reverse (Assemble.assembled (full_probe a.split)).some).concat p⟩

include hc idc p in
theorem marked_route :
    ∃ r : Route a.frame (M.hull e), r.carries a.framedPoint ⟨e,.base⟩ := by
  let B := M.hull e
  let z : B.Obj := ⟨e,.base⟩
  have x : a.frame.dg.Pretriangulated ∧ Table.Karoubi.closed a.frame.dg :=
    ⟨Table.Hull.pre (L:=(BRTV.free A.potential).dg) _ (Slice.pre _ _),
      Table.Hull.closed (Singularity.FullSource.closed a.chart.h) _⟩
  have y : B.dg.Pretriangulated ∧ Table.Karoubi.closed B.dg :=
    ⟨Table.Hull.pre (L:=M.dg) e hc,Table.Hull.closed idc e⟩
  obtain ⟨l,hl⟩ := Split.Replacement.regular (C:=a.frame) a.framedPoint
    (Table.Hull.generator (L:=(BRTV.free A.potential).dg) (point a.split)) x
  obtain ⟨r,hr⟩ := Split.Replacement.regular (C:=B) z
    (Table.Hull.generator (L:=M.dg) e) y
  obtain ⟨m,hm⟩ := DGRight.along (folded a p).some
  exact ⟨l.trans (m.trans r.symm),_,hl,_,hm,hr⟩

include hc idc p in
theorem raw_route : Nonempty (Route a.chart.geometry (M.hull e)) := by
  have x : Nonempty (Route a.chart.geometry a.frame) :=
    Slice.intrinsic (Route.identityLeg (BRTV.free A.potential))
      (K:=point a.split) (T:=point a.split) ⟨Table.Match.refl _ _⟩
  obtain ⟨r,_⟩ := marked_route a hc idc p
  exact ⟨x.some.trans r⟩

#print axioms folded
#print axioms marked_route
#print axioms raw_route
end Marked
end HigherReconstruction.Characteristic.K.HExt.Polar.Transfer
end
