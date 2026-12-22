import HigherReconstruction.DiagonalWalkDegree
import HigherReconstruction.DiagonalGraphLoops
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita
open Characteristic.Upper DiagonalRight DiagonalTower DiagonalCurved DiagonalWeights
  FormalDiagonalHessian DiagonalEnriched DiagonalDGA
open DiagonalClasses (cycles cls cls_eq cls_pick pick congr_two exacts onCycles onH onH_bij onH_cls)
universe u v w
variable {k : Type u} [Field k] {S : Type w} {i j n : ℤ}
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 100000
universe z
variable {J : Type z}


namespace Hoch
universe r s t
variable {T : Type s} {L : Table.{u,v,w} k S} {M : Table.{u,v,s} k T}


open Table.Walk

/-- External HH model at a small dg category. Degree zero uses the
actual signed multivariable cocycles on composable arrows and the
actual coboundary equation. No representative extension or
low-arity/center law is part of this input. -/
structure Model (L : Table.{u,v,w} k S) where
  groups : Values.{u,max v w r} k
  cls : Cycle L 0 → groups.X (-1)
  onto : Function.Surjective cls
  exactness : ∀ c e, cls c = cls e ↔ Cohomologous c e

namespace Model
variable (P : Model.{u,v,w,r} L) (Q : Model.{u,v,s,t} M)

def reading : Reading.{u,v,w,max v w r} L where
  groups := P.groups
  Rep := ULift.{r} (Cycle L 0)
  classOf x := P.cls x.down
  onto x := by
    obtain ⟨y,e⟩ := P.onto x
    exact ⟨⟨y⟩,e⟩
  jet x := x.down.jet
  coboundary x y h := ((P.exactness _ _).mp h).head_exact

def loops : P.reading.Loops where
  run x := x.down.output
  empty x := x.down.empty

theorem strict : P.loops.StrictLift := fun z =>
  ⟨⟨Cycle.fromCenter z⟩,Cycle.central_head z,Cycle.central_positive z⟩

variable (F : L.Embedding M)
def pullRep (q : Total F) (y : Q.reading.Rep) : P.reading.Rep :=
  ⟨Cycle.restrict q y.down⟩

theorem pull (q : Total F) (y : Q.reading.Rep) :
    P.loops.Pull Q.loops F (P.pullRep Q F q y) y :=
  Cycle.restrict_output q y.down

theorem restricts : P.loops.Restricts Q.loops F :=
  fun q y => ⟨_,P.pull Q F q y⟩

#print axioms reading
#print axioms strict
#print axioms restricts
#check Model
end Model
end Hoch
end HigherReconstruction.PointRecovery.Morita
end
