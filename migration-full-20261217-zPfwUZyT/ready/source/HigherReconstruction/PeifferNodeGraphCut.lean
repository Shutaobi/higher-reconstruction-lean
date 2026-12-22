import HigherReconstruction.PeifferNodeTargetSplit
import HigherReconstruction.DiagonalGraphCut

/-! # Read the original, unnormalized Morse input using graph restriction

Choose one framed comparison on each side and use the trail of the
restricted dg path.  No chosen map of centers or naturality square. -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node.Chart
open Characteristic.K Characteristic.K.Axis MatrixBar.FirstJet
open PointRecovery.Morita
open Periodic (Cat)
open HExt.Polar
universe u v
variable {k I J : Type u} [Field k] [CharZero k]
  [Fintype I] [DecidableEq I] [Fintype J]
  (A : Split k I J)
  (X Y : Cat.World.{u,u+1} k) (i : X.O) (j : Y.O)
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 4500

structure GraphInput where
  src : Route (point k).geometry (X.B.full (X.G.thickOf i)).world.enhancement
  tgt : Route A.normalized.chart.geometry (Y.B.full (Y.G.thickOf j)).world.enhancement
  left : MatrixBar.FirstJet.Chart.KellerData.{u,u,v} (point k)
  right : MatrixBar.FirstJet.Chart.KellerData.{u,u,v} A.normalized.chart

variable (D : GraphInput.{u,v} A X Y i j) (p : supportedPath X Y i j)
abbrev Walk :=
  Hoch.Trail ((D.src.trans p.route).trans D.tgt.symm) D.left.ambient D.right.ambient

theorem graph_count {α : k} (h : α*α = -1) (w : Walk A X Y i j D p) :
    Fintype.card A.residual = 1 ∧ A.o.isSome = true := by
  let a := A.normalized
  have z := (point k).proposition25_keller_cut a.chart (blocks k) a.blocks (normal k) a.normal
    X.B Y.B i j D.src D.tgt D.left D.right p w
  have zz := ((from_zero k h).trans z).trans
    (a.layout.modelCorner (fun _ => ⟨α,h⟩) a.chart.ad).symm
  have d : HExt.Deep (zeroColumn k) := HExt.Deep.zero
  obtain ⟨r,t⟩ := HExt.Deep.compare d a.reduced_deep true a.o.isSome zz
  exact ⟨r.symm.trans (one_axis k), t.symm⟩

#print axioms graph_count
end HigherReconstruction.ResidueDual.Node.Chart

