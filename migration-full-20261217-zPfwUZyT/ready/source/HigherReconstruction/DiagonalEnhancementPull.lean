import HigherReconstruction.DiagonalEnhancementZ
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


namespace Route
variable {C D : Category.{u,v,w} k}

/-- A pullback on ordinary centers explicitly constructed from this
zigzag, not an independently supplied comparison of vector spaces. -/
def center : {C D : Category.{u,v,w} k} → Route C D → D.dg.Center ≃ C.dg.Center
  | _,_,.forward F => F.center
  | _,_,.symm F => F.center.symm
  | _,_,.trans F G => G.center.trans F.center

theorem center_zero (r : Route C D) (z : D.dg.Center)
    {x : C.Obj} {y : D.Obj} (h : r.carries x y) :
    (r.center z).val x = 0 ↔ z.val y = 0 := by
  induction r with
  | forward F => exact F.center_zero z h.some
  | symm F ih =>
    have e := ih (F.center.symm z) h
    rw [Equiv.apply_symm_apply] at e
    exact e.symm
  | trans F G ih jh =>
    obtain ⟨a,u,v⟩ := h
    exact (ih (G.center z) u).trans (jh z v)

#print axioms center
#print axioms center_zero
end Route
end HigherReconstruction.PointRecovery.Morita
end
