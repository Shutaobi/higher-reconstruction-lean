import HigherReconstruction.PeifferNodeGraphCut
import HigherReconstruction.DiagonalGraphBook

/-! # The graph of the actual restricted comparison

Choose one Keller reading for each category.  Each edge of the
comparison, including a reversed edge, is then processed on that
reading.  No premise indexed by the final path is required. -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node.Chart
open Characteristic.K.HExt.Polar PointRecovery.Morita
open Periodic (Cat)
universe u v
variable {k I J : Type u} [Field k] [CharZero k]
  [Fintype I] [DecidableEq I] [Fintype J]
  (A : Split k I J)
  (X Y : Cat.World.{u,u+1} k) (i : X.O) (j : Y.O)
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 230000
set_option maxRecDepth 4500

structure Ledger where
  D : GraphInput.{u,v} A X Y i j
  book : Hoch.Book.{u,u,u+1,v} k
  first : book.atCategory (point k).geometry = D.left.ambient
  last : book.atCategory A.normalized.chart.geometry = D.right.ambient

def walk (L : Ledger.{u,v} A X Y i j) (p : supportedPath X Y i j) : Walk A X Y i j L.D p :=
  L.book.compile ((L.D.src.trans p.route).trans L.D.tgt.symm) L.first L.last

#print axioms walk
end HigherReconstruction.ResidueDual.Node.Chart

