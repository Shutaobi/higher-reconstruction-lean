import HigherReconstruction.DiagonalBRTVTest

/-! The actual Table Test comparison is right-natural in every
homogeneous degree, not only for closed degree-zero arrows. This
is the native dg-module map used to read a formal cone on singleton
representables. It makes no assumption on Q₂ or a localization. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table
open DiagonalTriangle (mappingCone)
universe u v w
variable {k : Type u} [Field k] {S : Type w}
variable {L : Table.{u,v,w} k S} {X Y Z U V : S}
variable (c : L.Test X Y Z)

def Test.coneRightGraded31 {n r t : ℤ} (e : n+r=t)
    (j : (L.hom U V).X r) (x : (mappingCone (L.post V c.f)).X n) :
    (mappingCone (L.post U c.f)).X t :=
  (L.m e x.1 j,L.m (show n+1+r=t+1 by omega) x.2 j)

theorem Test.check_rightGraded31 {n r t : ℤ} (e : n+r=t)
    (j : (L.hom U V).X r) (x : (mappingCone (L.post V c.f)).X n) :
    (c.check U).app t (c.coneRightGraded31 e j x) =
      L.m e ((c.check V).app n x) j := by
  let qn : (-1:ℤ)+(n+1)=n := by omega
  let qt : (-1:ℤ)+(t+1)=t := by omega
  let er : n+1+r=t+1 := by omega
  change L.m (zero_add t) c.i.val (L.m e x.1 j) +
      L.m qt c.h (L.m er x.2 j) =
    L.m e (L.m (zero_add n) c.i.val x.1 + L.m qn c.h x.2) j
  rw [← L.reassoc (zero_add n) e e (zero_add t) c.i.val x.1 j,
    ← L.reassoc qn e er qt c.h x.2 j,map_add,LinearMap.add_apply]

#print axioms Test.coneRightGraded31
#print axioms Test.check_rightGraded31
end HigherReconstruction.PointRecovery.Morita.Table
end
