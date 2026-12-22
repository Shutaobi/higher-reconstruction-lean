import HigherReconstruction.DiagonalBRTVLifting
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
variable (c : M.Test X Y Z) (f : M.ZMap X Y 0) (i : M.ZMap Y Z 0)
    (a : (M.hom X Y).X (-1)) (b : (M.hom Y Z).X (-1))

def adjust : (M.hom X Z).X (-1) :=
  c.h - M.m (add_zero (-1)) b c.f.val - M.m (zero_add (-1)) i.val a

theorem adjust_d (ef : f.val + d₁ (M.hom X Y) a = c.f.val)
    (ei : i.val + d₁ (M.hom Y Z) b = c.i.val) :
    d₁ (M.hom X Z) (c.adjust i a b) = M.m (zero_add 0) i.val f.val := by
  have sub (x y : (M.hom X Z).X (-1)) :
      d₁ (M.hom X Z) (x-y) = d₁ (M.hom X Z) x - d₁ (M.hom X Z) y :=
    ((M.hom X Z).d (-1)).map_sub x y
  have e : d₁ (M.hom X Z) c.h = M.m (zero_add 0) c.i.val c.f.val := c.dh
  rw [adjust,sub,sub,e,left₁,right₁,← ei,map_add,LinearMap.add_apply,
    add_sub_cancel_right,← ef,map_add,add_sub_cancel_right]

#print axioms adjust_d
end Test

end Table
end HigherReconstruction.PointRecovery.Morita
end
