import HigherReconstruction.DiagonalBRTVIdentity
import HigherReconstruction.DiagonalBRTVTest
import HigherReconstruction.DiagonalHolimInvariance

/-! The target of a represented Yoneda cone can be changed along
an actual closed isomorphism in H0. The first arrow is untouched and the
second is postcomposed by the specified cycle, not a selected equivalent map. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table
open DiagonalTower (Quasi)
open DiagonalTriangle (mappingCone)
open DiagonalClasses (pick cls_pick)
universe u v w
variable {k : Type u} [Field k] {O : Type w} {L : Table.{u,v,w} k O}
variable {X Y Z Z' U : O}

theorem post_quasi_of_invertible31 (a : L.ZMap Z Z' 0)
    (ha : L.Invertible (degreeZero a)) (U : O) : Quasi (post U a) := by
  obtain ⟨g,hga,hag⟩ := ha
  let b : L.ZMap Z' Z 0 := pick (L.hom Z' Z) 0 g
  have hb : degreeZero b = g := cls_pick g
  let m : L.Match Z Z' := ⟨a,b,
    (congrArg (fun t : L.Hom Z' Z 0 => L.comp (zero_add 0) t (degreeZero a)) hb).trans hga,
    (congrArg (fun t : L.Hom Z' Z 0 => L.comp (zero_add 0) (degreeZero a) t) hb).trans hag⟩
  exact m.post_quasi U

namespace Test
variable (c : L.Test X Y Z) (a : L.ZMap Z Z' 0)

def postTarget31 : L.Test X Y Z' where
  f := c.f
  i := L.zcomp (zero_add 0) a c.i
  h := L.m (zero_add (-1:ℤ)) a.val c.h
  dh := by
    have ha : (L.hom Z Z').d 0 a.val = 0 := a.property
    change (L.hom X Z').d (-1) (L.m (zero_add (-1:ℤ)) a.val c.h) =
      L.m (zero_add 0) (L.m (zero_add 0) a.val c.i.val) c.f.val
    rw [L.leibniz,ha,map_zero,LinearMap.zero_apply,zero_add,c.dh]
    exact (L.reassoc (zero_add 0) (zero_add 0) (zero_add 0) (zero_add 0)
      a.val c.i.val c.f.val).symm

theorem postTarget_check31 (U : O) (n : ℤ) (x : (mappingCone (post U c.f)).X n) :
    ((c.postTarget31 a).check U).app n x =
      ((post U a).comp (c.check U)).app n x := by
  let e : (-1:ℤ)+(n+1)=n := by omega
  change L.m (zero_add n) (L.m (zero_add 0) a.val c.i.val) x.1 +
      L.m e (L.m (zero_add (-1:ℤ)) a.val c.h) x.2 =
    L.m (zero_add n) a.val (L.m (zero_add n) c.i.val x.1 + L.m e c.h x.2)
  rw [map_add,
    L.reassoc (zero_add 0) (zero_add n) (zero_add n) (zero_add n) a.val c.i.val x.1,
    L.reassoc (zero_add (-1:ℤ)) e e (zero_add n) a.val c.h x.2]

theorem postTarget_represents31 (hc : c.represents) (ha : L.Invertible (degreeZero a)) :
    (c.postTarget31 a).represents := by
  intro U
  exact ((post_quasi_of_invertible31 a ha U).comp (hc U)).congr
    (fun n x => (c.postTarget_check31 a U n x).symm)

#print axioms post_quasi_of_invertible31
#print axioms postTarget31
#print axioms postTarget_check31
#print axioms postTarget_represents31
end Test
end HigherReconstruction.PointRecovery.Morita.Table
end
