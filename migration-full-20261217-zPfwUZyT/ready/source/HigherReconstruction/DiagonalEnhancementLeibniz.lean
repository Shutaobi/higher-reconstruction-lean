import HigherReconstruction.DiagonalEnhancementCore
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

theorem components (x y : Box L X Y a b i) (q : ℤ) :
    (x + twist q y).1 = x.1 + twist q y.1 ∧
    (x + twist q y).2.1 = x.2.1 + twist q y.2.1 ∧
    (x + twist q y).2.2 = x.2.2 + twist q y.2.2 := by
  unfold twist
  split <;> exact ⟨rfl,rfl,rfl⟩

theorem move_apply (L : Table.{u,v,w} k S) (e : i+j=n) (h : n=t)
    (x : (L.hom V W).X i) (y : (L.hom U V).X j) :
    move _ h (L.m e x y) = L.m (e.trans h) x y := by
  subst t
  rfl

theorem rule (e : i+j=n) (x : Box L X Y b c i) (y : Box L X Y a b j) :
    (hom m a c).d n (prod e x y) =
    prod (show i+1+j=n+1 by omega) ((hom m b c).d i x) y +
    twist i (prod (show i+(j+1)=n+1 by omega) x ((hom m a b).d j y)) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · rw [(components _ _ _).1]
    exact L.leibniz e x.1 y.1
  · rw [(components _ _ _).2.1]
    exact L.leibniz e x.2.1 y.2.1
  · rw [(components _ _ _).2.2,differential,differential,differential,block,block]
    dsimp only
    rw [core_product,
      move_left L (show i=i+1-1 by omega) e _ (core m x) y.1,
      move_right L (show j=j+1-1 by omega) e _ x.2.1 (core m y)]
    simp only [map_add,twist_map,move_apply]

#print axioms rule
end Stitch
end Table
end HigherReconstruction.PointRecovery.Morita
end
