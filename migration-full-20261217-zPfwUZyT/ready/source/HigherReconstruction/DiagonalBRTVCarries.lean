import HigherReconstruction.DiagonalBRTVLabels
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

namespace Route
variable {C D : Category.{u,v,w} k} (r : Route C D)

theorem cone {X Y Z : C.Obj} {U V W : D.Obj}
    (hx : r.carries X U) (hy : r.carries Y V) (hz : r.carries Z W) :
    C.dg.IsCone X Y Z ↔ D.dg.IsCone U V W := by
  let P := {a : C.Obj × D.Obj // r.carries a.1 a.2}
  let l : P → C.Obj := fun a => a.val.1
  let s : P → D.Obj := fun a => a.val.2
  have hl : Function.Surjective l := by
    intro x
    obtain ⟨y,h⟩ := r.total.1 x
    exact ⟨⟨(x,y),h⟩,rfl⟩
  have hs : Function.Surjective s := by
    intro y
    obtain ⟨x,h⟩ := r.total.2 y
    exact ⟨⟨(x,y),h⟩,rfl⟩
  let a : P := ⟨(X,U),hx⟩
  let b : P := ⟨(Y,V),hy⟩
  let c : P := ⟨(Z,W),hz⟩
  have e := (r.restrict l s (fun t => t.property)).cone a b c
  rw [Table.cone_full _ hl,Table.cone_full _ hs] at e
  exact e

#print axioms cone
end Route

end HigherReconstruction.PointRecovery.Morita
end
