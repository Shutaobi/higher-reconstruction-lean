import HigherReconstruction.DiagonalEnhancementShift
import HigherReconstruction.DiagonalEnhancementAssoc
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita
open Characteristic.Upper DiagonalRight DiagonalTower DiagonalCurved DiagonalWeights
  FormalDiagonalHessian DiagonalEnriched DiagonalDGA
open DiagonalClasses (cycles cls cls_eq cls_pick pick congr_two exacts onCycles onH onH_bij onH_cls)
universe u v w
variable {k : Type u} [Field k] {S : Type w} {i j n : ℤ}
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 100000
namespace Table
universe a b c
variable {T : Type a} {J : Type b} {K : Type c}
    {L : Table.{u,v,w} k S} {M : Table.{u,v,a} k T}
    {U V W Z : S} {q t l : ℤ}

namespace Stitch
variable {X Y : J → S} {a b c d : J}
variable (m : ∀ a, L.Match (X a) (Y a))

theorem at_self (C : Cochain.{u,v} k) (i : ℤ) :
    atD C i (i+1) rfl = C.d i := rfl

/-- The Leibniz rule before moving the off-diagonal to degree n+1-1. -/
theorem core_product (e : i+j=n) (x : Box L X Y b c i) (y : Box L X Y a b j) :
    core m (prod e x y) =
      (L.m e (core m x) y.1 + twist (i+1)
        (L.m (show i+1+(j-1)=n by omega) ((L.hom (Y b) (Y c)).d i x.2.1) y.2.2)) +
      twist i (L.m (show i-1+(j+1)=n by omega) x.2.2 ((L.hom (X a) (X b)).d j y.1) +
        twist i (L.m e x.2.1 (core m y))) := by
  rw [core,block,fst,snd,map_add,twist_map,
    d_at L _ (show i-1+1=i by omega) rfl _ x.2.2 y.1,
    d_at L _ rfl (show j-1+1=j by omega) _ x.2.1 y.2.2]
  rw [core,core]
  simp only [map_sub,LinearMap.sub_apply]
  rw [← L.reassoc (zero_add i) e e (zero_add n) (m c).f.val x.1 y.1,
    L.reassoc e (add_zero n) (add_zero j) e x.2.1 y.2.1 (m a).f.val,
    L.reassoc (add_zero i) e (zero_add j) e x.2.1 (m b).f.val y.1,
    minus_sign,twist_succ,at_self,at_self]
  unfold twist
  split <;> abel

#print axioms core_product
end Stitch
end Table
end HigherReconstruction.PointRecovery.Morita
end
