import HigherReconstruction.PeifferNodePointChart
import HigherReconstruction.DiagonalDirectCut

/-! # The node end of the k-linear, unmarked point comparison

All center compatibility is for the very supported path supplied, with
the given comparisons to the two finite framed point models. -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node.Chart
open Characteristic.K Characteristic.K.Axis MatrixBar.FirstJet
open PointRecovery.Morita
open Periodic (Cat)
universe u w
variable {k : Type u} [Field k] [CharZero k]
variable {I : Type u} [Fintype I] [DecidableEq I] {T : Finset I}
  {b : I → MvPowerSeries I k}
  (C : MatrixBar.FirstJet.Chart T b)
  {J : Type w} [Fintype J] {y z : J → I} {o : Option I}
  (B : Hyper.Blocks T b y z) (shape : PointRecovery.Corner.Normal o y z b)
  (X Y : Cat.World.{u,u+1} k) (i : X.O) (j : Y.O)
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 4500

abbrev supportedPath :=
  Cat.Path (X.B.full (X.G.thickOf i)).world (Y.B.full (Y.G.thickOf j)).world

structure Probes (p : supportedPath X Y i j) where
  src : Route (point k).geometry (X.B.full (X.G.thickOf i)).world.enhancement
  tgt : Route C.geometry (Y.B.full (Y.G.thickOf j)).world.enhancement
  arrow : MatrixBar.FirstJet.Chart.KellerArrow (column k) b
  left : MatrixBar.FirstJet.Chart.Character (point k)
  right : MatrixBar.FirstJet.Chart.Character C
  pairL : (point k).PairNatural left
  pairR : C.PairNatural right
  center : (point k).CenterNatural C ((src.trans p.route).trans tgt.symm) arrow left right

include shape in
theorem to_corner {α : k} (h : α*α = -1) (p : supportedPath X Y i j)
    (m : Probes C X Y i j p) :
    Zigzag (Characteristic.K.Axis.Residual.Square.algebra (zeroColumn k))
      (B.ordinaryP C.ad (fun _ => false)).algebra :=
  (from_zero k h).trans
    ((point k).proposition25_direct_cut C (blocks k) B (normal k) shape
      X.B Y.B i j m.src m.tgt m.arrow m.left m.right m.pairL m.pairR p m.center)

#print axioms to_corner
end HigherReconstruction.ResidueDual.Node.Chart

