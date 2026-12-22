import HigherReconstruction.PeifferNodeDirectCut
import HigherReconstruction.HHBarCharHExtBridge

/-! # Extracting the target residual count from the actual supported comparison -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node.Chart
open Characteristic.K Characteristic.K.Axis MatrixBar.FirstJet
open Characteristic.K.Axis.Residual
open PointRecovery.Morita
open Periodic (Cat)
universe u w
variable {k : Type u} [Field k] [CharZero k]
variable {I : Type u} [Fintype I] [DecidableEq I] {T : Finset I}
  {b : I → MvPowerSeries I k}
  (C : MatrixBar.FirstJet.Chart T b)
  {J : Type w} [Fintype J] {y z : J → I} {o : Option I}
  (B : Hyper.Blocks T b y z) (shape : PointRecovery.Corner.Normal o y z b)
  (L : Layout B o)
  (X Y : Cat.World.{u,u+1} k) (i : X.O) (j : Y.O)
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 210000
set_option maxRecDepth 4500

include L shape in
theorem read_count {α : k} (h : α*α = -1) (p : supportedPath X Y i j)
    (m : Probes C X Y i j p) :
    Fintype.card (Small.Rest (Characteristic.K.Axis.Residual.axes y z o)) = 1 ∧ o.isSome = true := by
  have zz := (to_corner C B shape X Y i j h p m).trans
    (L.modelCorner (fun _ => ⟨α,h⟩) C.ad).symm
  have d : HExt.Deep (zeroColumn k) := HExt.Deep.zero
  have d' := HExt.deep_simple y (PointRecovery.Corner.ordinary_shape B shape C.clean.2)
  obtain ⟨r,t⟩ := HExt.Deep.compare d d' true o.isSome zz
  exact ⟨r.symm.trans (one_axis k), t.symm⟩

#print axioms read_count
end HigherReconstruction.ResidueDual.Node.Chart

