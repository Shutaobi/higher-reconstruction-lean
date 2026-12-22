import HigherReconstruction.DiagonalSelectedTwRightYoneda
import HigherReconstruction.DiagonalBRTVAdmitShift
import HigherReconstruction.DiagonalDesuspend
/-! Arbitrary shifts in the right-module dg category. Both closed
homogeneous inverses, including negative suspensions, are retained. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.DGRight
open DiagonalRight DiagonalTower DiagonalWeights DiagonalEnriched DiagonalTriangle
open DiagonalClasses (cycles cls cls_eq cls_pick pick congr_two exacts onCycles onH onH_bij onH_cls)
variable {k O : Type} [Field k] {Q : Source.{0,0,0} k}
    {X Y Z : ModuleR Q} {p q n : ℤ}
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 7600


theorem shift_join (a : (all Q).Shift X Y p) (b : (all Q).Shift Y Z q)
    (e : q+p=n) : (all Q).Shift X Z n := by
  obtain ⟨i,j,ji,ij⟩ := a
  obtain ⟨u,v,vu,uv⟩ := b
  have d : -p + -q = -n := by omega
  refine ⟨(all Q).comp e u i,(all Q).comp d j v,?_,?_⟩
  · rw [(all Q).reassocH d (neg_add_cancel n) (show -q+n=p by omega) (neg_add_cancel p),
      ← (all Q).reassocH (neg_add_cancel q) (zero_add p) e (show -q+n=p by omega),vu,
      (Table.unitH i).1,ji]
  · rw [(all Q).reassocH e (add_neg_cancel n) (show p+ -n= -q by omega) (add_neg_cancel q),
      ← (all Q).reassocH (add_neg_cancel p) (zero_add (-q)) d (show p+ -n= -q by omega),ij,
      (Table.unitH v).1,uv]

theorem shift_up (s : Up X Y) : (all Q).Shift X Y 1 := by
  let u : (all Q).ZMap X Y 1 := ⟨s.up,s.up_closed⟩
  let v : (all Q).ZMap Y X (-1) := ⟨s.down,s.down_closed⟩
  refine ⟨cls ((all Q).hom X Y) 1 u,cls ((all Q).hom Y X) (-1) v,?_,?_⟩
  · rw [Table.comp_cls]
    exact congrArg (cls (maps X X) 0) (Subtype.ext s.down_up)
  · rw [Table.comp_cls]
    exact congrArg (cls (maps Y Y) 0) (Subtype.ext s.up_down)

theorem shift_down (s : Up X Y) : (all Q).Shift Y X (-1) := by
  obtain ⟨i,j,ji,ij⟩ := shift_up s
  exact ⟨j,i,ij,ji⟩

theorem all_shifts (Q : Source.{0,0,0} k) : (all Q).Shifts := by
  intro M n
  induction n using Int.induction_on with
  | zero =>
    exact ⟨M,(all Q).ident M,(all Q).ident M,(Table.unitH ((all Q).ident M)).1,
      (Table.unitH ((all Q).ident M)).1⟩
  | succ i ih =>
    obtain ⟨N,v⟩ := ih
    exact ⟨suspend N,shift_join (shift_up (Up.suspension N)) v (by omega)⟩
  | pred i ih =>
    obtain ⟨N,v⟩ := ih
    exact ⟨Lower.module N,shift_join (shift_down (Lower.iso N)) v (by omega)⟩

#print axioms shift_join
#print axioms shift_up
#print axioms shift_down
#print axioms all_shifts
end HigherReconstruction.PointRecovery.Morita.DGRight
end
