import HigherReconstruction.DiagonalBRTVGhost
import HigherReconstruction.DiagonalBRTVOrthogonal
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

theorem factor_obstruction (u : L.ZMap Z T (n+1)) (j : (L.hom Y T).X n)
    (dj : (L.hom Y T).d n j = L.m (add_zero (n+1)) u.val c.i.val)
    (b : (L.hom Z Y).X 0) (a : (L.hom Z X).X 1)
    (db : (show (L.hom Z Y).X 1 from (L.hom Z Y).d 0 b) + L.m (zero_add 1) c.f.val a = 0) :
    L.m (add_zero (n+1)) u.val (L.m (zero_add 0) c.i.val b +
      L.m (show -1+(1:ℤ)=0 by decide) c.h a) =
    (L.hom Z T).d n (L.m (add_zero n) j b) + L.m rfl (c.obstruction u j) a := by
  rw [map_add,L.leibniz,dj,obstruction,map_sub,LinearMap.sub_apply,twist_map,
    DiagonalDual.twist_apply,L.reassoc (add_zero (n+1)) (add_zero (n+1)) (zero_add 0)
      (add_zero (n+1)),L.reassoc (show n+1+ -1=n by omega) rfl
      (show -1+(1:ℤ)=0 by decide) (add_zero (n+1)),
    L.reassoc (add_zero n) rfl (zero_add 1) rfl,twist_succ]
  have d : (L.hom Z Y).d 0 b = -L.m (zero_add (0+1)) c.f.val a :=
    eq_neg_of_add_eq_zero_left db
  rw [d,map_neg]
  have aux {D : Type v} [AddCommGroup D] (x y t : D) :
      x+y = x+twist n (-t)+(y- -twist n t) := by
    unfold twist
    split <;> abel
  exact aux _ _ (L.m rfl j (L.m (zero_add 1) c.f.val a))

/-- Contravariant vanishing on cones from the covariant dg
Yoneda test. No contravariant long exact sequence is assumed. -/
theorem detect (hc : c.represents) (hx : Acyclic (L.hom X T))
    (hy : Acyclic (L.hom Y T)) : Acyclic (L.hom Z T) := by
  intro n z hz
  let u : L.ZMap Z T (n+1) := ⟨z,hz⟩
  obtain ⟨b,a,db,da,q,e⟩ := c.id_pair hc
  obtain ⟨j,dj⟩ := hy n _ (L.compose_closed (add_zero (n+1)) u c.i)
  have o := Detection.boundary hx _ (c.d_obstruction u j dj)
  change ∃ w, (L.hom Z T).d n w = u.val
  apply (boundary_at _).mp
  rw [← (L.unit u.val).2,← e,map_add,c.factor_obstruction u j dj b a db]
  refine Submodule.add_mem _ (Submodule.add_mem _ ((boundary_at _).mpr ⟨_,rfl⟩)
    (L.left rfl o (show L.ZMap Z X 1 from ⟨a,da⟩))) (L.right _ u ?_)
  exact (boundary_at (n:=(-1)) _).mpr ⟨q,rfl⟩

#print axioms factor_obstruction
#print axioms detect
end Test
end Table
end HigherReconstruction.PointRecovery.Morita
end
