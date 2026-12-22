import HigherReconstruction.DiagonalBRTVPerfModel
import HigherReconstruction.DiagonalBRTVEligible
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita
open Characteristic.Upper DiagonalRight DiagonalTower DiagonalCurved DiagonalWeights
  FormalDiagonalHessian DiagonalEnriched DiagonalDGA
open DiagonalClasses (cycles cls cls_eq cls_pick pick congr_two exacts onCycles onH onH_bij onH_cls)
universe u v w
variable {k : Type u} [Field k] {S : Type w} {i j n : ℤ}
set_option maxHeartbeats 720000
set_option synthInstance.maxHeartbeats 100000


open DiagonalTriangle
set_option maxRecDepth 3600

/-- Passing to *any given* perfect-module presentations, using
the actual Yoneda arrows. This does not declare the source itself to
be the enhanced category of perfect modules. -/
def Route.onPerfect {C D : Category.{u,v,w} k} (r : Route C D)
    (h : C.dg.Pretriangulated ∧ Table.Karoubi.closed C.dg)
    (P : PerfModel C) (Q : PerfModel D) : OnPerfect C D :=
  ⟨P,Q,((Route.forward (P.collapse h.1 h.2)).symm.trans r).trans
    (.forward (Q.collapse (r.pre.mp h.1) (r.karoubi.mp h.2)))⟩

theorem Route.onPerfect_tracks {C D : Category.{u,v,w} k} (r : Route C D)
    (h : C.dg.Pretriangulated ∧ Table.Karoubi.closed C.dg)
    (P : PerfModel C) (Q : PerfModel D)
    {x : C.Obj} {y : D.Obj} (t : r.carries x y) :
    (r.onPerfect h P Q).equiv.carries (P.yoneda.obj x) (Q.yoneda.obj y) :=
  ⟨y,⟨x,⟨Table.Match.refl _ _⟩,t⟩,⟨Table.Match.refl _ _⟩⟩

#print axioms Route.onPerfect
#print axioms Route.onPerfect_tracks

end HigherReconstruction.PointRecovery.Morita
end
