import HigherReconstruction.DiagonalGraphReading
import HigherReconstruction.DiagonalGraphSeam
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


open Table.Graph
universe d e
variable (F : L.Embedding M)
    (A : Reading.{u,v,w,r} L) (B : Reading.{u,v,s,t} M)

/-- The two literal restrictions of Keller §4.5. The graph is not
an arbitrary intermediate object, but the upper triangular category
with its actual Hom complexes. No equality on centers is an input. -/
structure Square (F : L.Embedding M)
    (A : Reading.{u,v,w,r} L) (B : Reading.{u,v,s,t} M) where
  middle : Reading.{u,v,max w s,d} (glue F)
  l : Transfer middle.groups A.groups
  r : Transfer middle.groups B.groups
  left : middle.Rep → A.Rep
  right : middle.Rep → B.Rep
  literalL : ∀ x i, ((A.jet (left x)).z i) = lval F (middle.jet x) i
  literalR : ∀ x i, ((B.jet (right x)).z i) = rval F (middle.jet x) i
  toL : ∀ x, l.run (-1) (middle.classOf x) = A.classOf (left x)
  toR : ∀ x, r.run (-1) (middle.classOf x) = B.classOf (right x)

#check Square
end Hoch
end HigherReconstruction.PointRecovery.Morita
end
