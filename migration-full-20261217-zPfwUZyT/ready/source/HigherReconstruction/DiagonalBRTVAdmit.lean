import HigherReconstruction.DiagonalBRTVHull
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

namespace Table
variable {L : Table.{u,v,w} k S}

open ConeTransport
variable {M : Table.{u,v,w} k S} {X Y Z : S}

/-- A specified closed arrow, not just the pair of endpoints, admits
a represented cone. -/
def HasCone {L : Table.{u,v,w} k S} {X Y : S} (f : L.ZMap X Y 0) (Z : S) : Prop :=
  ∃ c : L.Test X Y Z, c.f = f ∧ c.represents

def Cones (L : Table.{u,v,w} k S) : Prop :=
  ∀ X Y, ∀ f : L.ZMap X Y 0, ∃ Z, HasCone f Z

namespace Test

/-- When the initial arrow is prescribed, lift the second cycle
and the homotopy without ever changing that first arrow. -/
theorem pull_for (F : L.Arrow M) (f : L.ZMap X Y 0)
    (c : M.Test X Y Z) (e : c.f = onCycles (F.f X Y) 0 f) (hc : c.represents) :
    HasCone f Z := by
  obtain ⟨i,b,eb⟩ := lift0 F c.i
  have ea : (onCycles (F.f X Y) 0 f).val + d₁ (M.hom X Y) 0 = c.f.val := by
    rw [e,show d₁ (M.hom X Y) 0 = 0 from map_zero _,add_zero]
  obtain ⟨t,dt,l,et⟩ := lift₁ F f i _ (c.adjust_d (onCycles (F.f X Y) 0 f)
    (onCycles (F.f Y Z) 0 i) 0 b ea eb)
  let s : L.Test X Y Z := ⟨f,i,t,dt⟩
  refine ⟨s,rfl,(s.push_iff F).mp ?_⟩
  refine (row (c:=s.push F) (c':=c) b l e eb ?_).mp hc
  change (F.f X Z).app (-1) t +
    (M.m (add_zero (-1)) b ((onCycles (F.f X Y) 0 f).val) + d₂ (M.hom X Z) l) = c.h
  rw [← e, add_left_comm, ← add_assoc]
  rw [adjust,map_zero,sub_zero] at et
  have aux {D : Type v} [AddCommGroup D] (p q s x : D)
      (h : p+s=x-q) : q+p+s=x := by rw [add_assoc,h,add_sub_cancel]
  exact aux _ _ _ _ et
end Test

theorem Arrow.has_cone (F : L.Arrow M) (f : L.ZMap X Y 0) :
    HasCone f Z ↔ HasCone (onCycles (F.f X Y) 0 f) Z := by
  constructor
  · rintro ⟨c,rfl,h⟩
    exact ⟨c.push F,rfl,(c.push_iff F).mpr h⟩
  · rintro ⟨c,e,h⟩;exact Test.pull_for F f c e h

theorem Arrow.cones (F : L.Arrow M) : L.Cones ↔ M.Cones := by
  constructor
  · intro t X Y f
    obtain ⟨g,a,e⟩ := Test.lift0 F f
    obtain ⟨Z,h⟩ := t X Y g
    obtain ⟨c,ec,hc⟩ := (F.has_cone g).mp h
    have ea : c.f.val+d₁ (M.hom X Y) a = f.val := by rw [ec];exact e
    exact ⟨Z,c.move f a ea,rfl,(c.move_iff f a ea).mpr hc⟩
  · intro t X Y f
    obtain ⟨Z,h⟩ := t X Y (onCycles (F.f X Y) 0 f)
    exact ⟨Z,(F.has_cone f).mpr h⟩

#print axioms Test.pull_for
#print axioms Arrow.has_cone
#print axioms Arrow.cones
end Table
end HigherReconstruction.PointRecovery.Morita
end
