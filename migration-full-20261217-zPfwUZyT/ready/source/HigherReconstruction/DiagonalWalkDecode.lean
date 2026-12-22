import HigherReconstruction.DiagonalWalkPanels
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


open Table.Graph Table.Walk
variable {B : DiagonalDGA.Algebra.{u,v} k} {V : Values.{u,t} k}
    {P : Model.{u,v,0,w} (Table.single B)} {E : Type r} {cls : E → V.X (-1)}
    {read : E → Terms.Output B.c}

namespace Decoder
universe d
variable (D : Decoder P V E cls read)
    {F : (Table.single B).Embedding M} {q : Total F}
    {Q : Model.{u,v,s,d} M} (G : FullMap F q P Q)

def via : Transfer Q.groups V := G.run.thenMap D.run

theorem via_bij (h : G.run.Bij) : (D.via G).Bij := Transfer.bij_comp h D.bij

def image (F : (Table.single B).Embedding M) (q : Total F) (z : Cycle M 0) : E :=
  D.rep (Cycle.restrict q z)

theorem along (F : (Table.single B).Embedding M) (q : Total F) (z : Cycle M 0) :
    Terms.Along (F.arrow.f () ()) (read (D.image F q z)) (z.output (F.obj ())) := by
  rw [image,D.literal]
  exact Cycle.restrict_output q z ()

theorem via_class (z : Cycle M 0) :
    (D.via G).run (-1) (Q.cls z) = cls (D.image F q z) := by
  change D.run.run (-1) (G.run.run (-1) (Q.cls z)) = _
  rw [G.induces,D.quotient]; rfl

#print axioms via_bij
#print axioms along
#print axioms via_class
end Decoder
end Hoch
end HigherReconstruction.PointRecovery.Morita
end
