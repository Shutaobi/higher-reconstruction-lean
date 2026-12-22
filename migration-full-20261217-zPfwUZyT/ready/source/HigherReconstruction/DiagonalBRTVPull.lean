import HigherReconstruction.DiagonalBRTVAdjust
import HigherReconstruction.DiagonalBRTVRow
import HigherReconstruction.DiagonalBRTVSliding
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
variable {L M : Table.{u,v,w} k S} {X Y Z T : S}
open ConeTransport

namespace Test

/-- Lift the first two cycles and the null-homotopy as a single cone
comparison. Neither vertical arrow is required to be a surjection. -/
theorem pull (c : M.Test X Y Z) (F : L.Arrow M) (hc : c.represents) :
    L.IsCone X Y Z := by
  obtain ⟨f,a,ea⟩ := lift0 F c.f
  obtain ⟨i,b,eb⟩ := lift0 F c.i
  obtain ⟨t,dt,l,et⟩ := lift₁ F f i _ (c.adjust_d (onCycles (F.f X Y) 0 f)
    (onCycles (F.f Y Z) 0 i) a b ea eb)
  let s : L.Test X Y Z := ⟨f,i,t,dt⟩
  let m := (s.push F).move c.f a ea
  refine ⟨s,(s.push_iff F).mp (((s.push F).move_iff c.f a ea).mp ?_)⟩
  refine (row (c:=m) (c':=c) b l rfl eb ?_).mp hc
  change (F.f X Z).app (-1) t + M.m (zero_add (-1)) ((F.f Y Z).app 0 i.val) a +
    (M.m (add_zero (-1)) b c.f.val + d₂ (M.hom X Z) l) = c.h
  have moveAdd {D : Type v} [AddCommGroup D] (p q r s x : D)
      (h : p + s = x - r - q) : p+q+(r+s) = x := by
    calc
      _ = p+s+r+q := by abel
      _ = _ := by rw [h];abel
  exact moveAdd _ _ _ _ _ et

end Test

theorem Arrow.cone (F : L.Arrow M) (X Y Z : S) : L.IsCone X Y Z ↔ M.IsCone X Y Z := by
  constructor
  · rintro ⟨c,h⟩;exact ⟨c.push F,(c.push_iff F).mpr h⟩
  · rintro ⟨c,h⟩;exact c.pull F h

theorem Path.cone (F : L.Path M) (X Y Z : S) : L.IsCone X Y Z ↔ M.IsCone X Y Z := by
  induction F with
  | right f => exact f.cone X Y Z
  | symm _ h => exact h.symm
  | trans _ _ h g => exact h.trans g

#print axioms Test.pull
#print axioms Arrow.cone
#print axioms Path.cone

end Table
end HigherReconstruction.PointRecovery.Morita
end
