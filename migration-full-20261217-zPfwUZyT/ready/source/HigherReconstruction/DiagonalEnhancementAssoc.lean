import HigherReconstruction.DiagonalEnhancementProduct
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

theorem sign_left (L : Table.{u,v,w} k S) (e : i+j=n) (r : ℤ)
    (x : (L.hom V W).X i) (y : (L.hom U V).X j) :
    L.m e (twist r x) y = twist r (L.m e x y) := by
  unfold twist
  split
  · rfl
  · rw [map_neg,LinearMap.neg_apply]

theorem assoc (e : i+j=n) (h : n+q=t) (x : Box L X Y c d i)
    (y : Box L X Y b c j) (z : Box L X Y a b q) :
    prod h (prod e x y) z = prod (show i+(j+q)=t by omega) x (prod rfl y z) := by
  refine Prod.ext (L.assoc e h x.1 y.1 z.1) (Prod.ext (L.assoc e h x.2.1 y.2.1 z.2.1) ?_)
  rw [block,block,block,block,snd,fst,map_add,LinearMap.add_apply,sign_left,map_add,twist_map]
  rw [L.reassoc _ _ rfl (show i-1+(j+q)=t-1 by omega) x.2.2 y.1 z.1,
    L.reassoc _ _ (show j-1+q=j+q-1 by omega) (show i+(j+q-1)=t-1 by omega)
      x.2.1 y.2.2 z.1,
    L.reassoc _ _ (show j+(q-1)=j+q-1 by omega) (show i+(j+q-1)=t-1 by omega)
      x.2.1 y.2.1 z.2.2]
  subst n
  rw [twist_sum,add_assoc]
  unfold twist
  split <;> simp only [neg_add]

theorem d_at (L : Table.{u,v,w} k S) (e : i+j=n)
    (a : i+1=q) (b : j+1=l) (c : n+1=t)
    (x : (L.hom V W).X i) (y : (L.hom U V).X j) :
    atD (L.hom U W) n t c (L.m e x y) =
      L.m (show q+j=t by omega) (atD (L.hom V W) i q a x) y +
      twist i (L.m (show i+l=t by omega) x (atD (L.hom U V) j l b y)) := by
  subst q l t
  exact L.leibniz e x y

#print axioms assoc
#print axioms d_at
end Stitch
end Table
end HigherReconstruction.PointRecovery.Morita
end
