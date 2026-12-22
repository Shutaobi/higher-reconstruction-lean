import HigherReconstruction.DiagonalBRTVDerivative
import HigherReconstruction.DiagonalBRTVIso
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

theorem lift0 (F : L.Arrow M) (u : M.ZMap X Y 0) :
    ∃ x : L.ZMap X Y 0, ∃ a, (F.f X Y).app 0 x.val + d₁ (M.hom X Y) a = u.val := by
  have ht := (F.quasi X Y).lift (-1)
  norm_num at ht
  obtain ⟨x,hx,a,ha⟩ := ht u.val u.property
  exact ⟨⟨x,hx⟩,a,ha⟩

theorem lift₁ (F : L.Arrow M) (f : L.ZMap X Y 0) (i : L.ZMap Y Z 0)
    (t : (M.hom X Z).X (-1))
    (ht : d₁ (M.hom X Z) t = M.m (zero_add 0) ((F.f Y Z).app 0 i.val)
      ((F.f X Y).app 0 f.val)) :
    ∃ h, d₁ (L.hom X Z) h = L.m (zero_add 0) i.val f.val ∧
      ∃ l, (F.f X Z).app (-1) h + d₂ (M.hom X Z) l = t := by
  have a := @primitive _ _ _ _ (F.f X Z) (F.quasi X Z) (-2)
  norm_num at a
  rw [← F.mul] at ht
  exact a (L.compose_closed (zero_add 0) i f) ht

theorem left₁ (b : (M.hom Y Z).X (-1)) (f : M.ZMap X Y 0) :
    d₁ (M.hom X Z) (M.m (add_zero (-1)) b f.val) = M.m (zero_add 0)
      (d₁ (M.hom Y Z) b) f.val := by
  unfold d₁
  rw [M.leibniz,show (M.hom X Y).d 0 f.val = 0 from f.property,map_zero,twist_zero,add_zero]
  rfl

theorem right₁ (i : M.ZMap Y Z 0) (a : (M.hom X Y).X (-1)) :
    d₁ (M.hom X Z) (M.m (zero_add (-1)) i.val a) = M.m (zero_add 0) i.val
      (d₁ (M.hom X Y) a) := by
  unfold d₁
  rw [M.leibniz,show (M.hom Y Z).d 0 i.val = 0 from i.property,
    map_zero,LinearMap.zero_apply,zero_add]
  rfl

#print axioms lift0
#print axioms lift₁
#print axioms left₁
#print axioms right₁
end Test

end Table
end HigherReconstruction.PointRecovery.Morita
end
