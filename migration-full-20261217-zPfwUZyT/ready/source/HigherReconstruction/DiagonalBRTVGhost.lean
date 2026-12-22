import HigherReconstruction.DiagonalBRTVAdmitShift
import HigherReconstruction.DiagonalBRTVPost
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
variable (c : L.Test X Y Z)

/-- Lift the identity of a cone vertex to the ordinary cone complex,
retaining the boundary correction. -/
theorem id_pair (hc : c.represents) :
    ∃ b : (L.hom Z Y).X 0, ∃ a : (L.hom Z X).X 1,
      (show (L.hom Z Y).X 1 from (L.hom Z Y).d 0 b) + L.m (zero_add 1) c.f.val a = 0 ∧
      (L.hom Z X).d 1 a = 0 ∧
      ∃ q : (L.hom Z Z).X (-1),
        L.m (zero_add 0) c.i.val b + L.m (show -1+(1:ℤ)=0 by decide) c.h a +
          d₁ (L.hom Z Z) q = L.id Z := by
  have ht := (hc Z).lift (-1)
  norm_num at ht
  obtain ⟨⟨b,a⟩,h,q,e⟩ := ht (L.id Z) (L.closed Z)
  exact ⟨b,a,congrArg Prod.fst h,neg_eq_zero.mp (congrArg Prod.snd h),q,e⟩

/-- The obstruction after killing a map on the right-hand summand
is a cycle in the shifted left-hand Hom. -/
def obstruction (u : L.ZMap Z T (n+1)) (j : (L.hom Y T).X n) : (L.hom X T).X n :=
  L.m (show n+1+ -1=n by omega) u.val c.h - twist (n+1) (L.m (add_zero n) j c.f.val)

theorem d_obstruction (u : L.ZMap Z T (n+1)) (j : (L.hom Y T).X n)
    (dj : (L.hom Y T).d n j = L.m (add_zero (n+1)) u.val c.i.val) :
    (L.hom X T).d n (c.obstruction u j) = 0 := by
  rw [obstruction,map_sub,twist_map,L.leibniz,L.leibniz,
    show (L.hom Z T).d (n+1) u.val = 0 from u.property,
    show (L.hom X Y).d 0 c.f.val = 0 from c.f.property,
    map_zero,LinearMap.zero_apply,zero_add,map_zero,twist_zero,add_zero,c.dh,dj,
    L.reassoc (add_zero (n+1)) (add_zero (n+1)) (zero_add 0) (add_zero (n+1))]
  exact sub_self _

#print axioms id_pair
#print axioms d_obstruction
end Test
end Table
end HigherReconstruction.PointRecovery.Morita
end
