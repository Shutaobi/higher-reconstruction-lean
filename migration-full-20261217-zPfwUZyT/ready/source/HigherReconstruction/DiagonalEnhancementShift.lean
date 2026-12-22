import HigherReconstruction.DiagonalEnhancementProduct
import HigherReconstruction.DiagonalEnhancementAction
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

/-- Shifts in the bridge complex use the literal type X(n+1−1). -/
def move (C : Cochain.{u,v} k) (e : i=j) : C.X i ≃ₗ[k] C.X j :=
  e ▸ LinearEquiv.refl _ _

theorem move_left (L : Table.{u,v,w} k S) (a : i=q) (e : i+j=n) (e' : q+j=t)
    (x : (L.hom V W).X i) (y : (L.hom U V).X j) :
    L.m e' (move _ a x) y = move _ (show n=t by omega) (L.m e x y) := by
  subst q n t
  rfl

theorem move_right (L : Table.{u,v,w} k S) (a : j=q) (e : i+j=n) (e' : i+q=t)
    (x : (L.hom V W).X i) (y : (L.hom U V).X j) :
    L.m e' x (move _ a y) = move _ (show n=t by omega) (L.m e x y) := by
  subst q n t
  rfl

variable (m : ∀ a, L.Match (X a) (Y a))
def hom (a b : J) : Cochain.{u,v} k :=
  Bridge.box (post (X a) (m b).f) (pre (Y b) (m a).f)

def core (x : Box L X Y a b i) : (L.hom (X a) (Y b)).X i :=
  L.m (zero_add i) (m b).f.val x.1 - L.m (add_zero i) x.2.1 (m a).f.val -
    atD (L.hom (X a) (Y b)) (i-1) i (by omega) x.2.2

theorem differential (x : Box L X Y a b i) :
    (hom m a b).d i x = ((L.hom (X a) (X b)).d i x.1,(L.hom (Y a) (Y b)).d i x.2.1,
      move _ (show i=i+1-1 by omega) (core m x)) := rfl

theorem closed (a : J) : (hom m a a).d 0 (one L X Y a) = 0 := by
  rw [differential]
  refine Prod.ext (L.closed _) (Prod.ext (L.closed _) ?_)
  change move _ _ (core m (one L X Y a)) = 0
  rw [core,one]
  simp only [(L.unit (m a).f.val).2,(L.unit (m a).f.val).1,sub_self,map_zero]

#print axioms differential
#print axioms closed
end Stitch
end Table
end HigherReconstruction.PointRecovery.Morita
end
