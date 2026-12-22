import HigherReconstruction.DiagonalBRTVNativeConeTestRightChain31

/-! Naturality of the actual represented Test under precomposition
by a given closed arrow. No choice of representatives for all
classes is required. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table
open DiagonalClasses (cls exacts onH onH_cls)
open DiagonalTriangle (mappingCone)
universe u v w
variable {k : Type u} [Field k] {S : Type w}
variable {L : Table.{u,v,w} k S} {X Y Z U V : S}

theorem Test.check_rightClosed31 (c : L.Test X Y Z) (j : L.ZMap U V 0) (n : ℤ)
    (x : (mappingCone (L.post V c.f)).X n) :
    (c.check U).app n ((conePostRightClosedChain31 c.f j).app n x) =
      (rightClosedChain31 (W:=Z) j).app n ((c.check V).app n x) := by
  let q : (-1:ℤ)+(n+1)=n := by omega
  change L.m (zero_add n) c.i.val (L.m (add_zero n) x.1 j.val) +
      L.m q c.h (L.m (add_zero (n+1)) x.2 j.val) =
    L.m (add_zero n) (L.m (zero_add n) c.i.val x.1 + L.m q c.h x.2) j.val
  rw [← L.reassoc (zero_add n) (add_zero n) (add_zero n) (zero_add n) c.i.val x.1 j.val,
    ← L.reassoc q (add_zero n) (add_zero (n+1)) q c.h x.2 j.val,map_add,LinearMap.add_apply]

theorem Test.onH_rightClosed31 (c : L.Test X Y Z) (j : L.ZMap U V 0)
    (x : DiagonalClasses.H (mappingCone (L.post V c.f)) 0) :
    onH (c.check U) 0 (onH (conePostRightClosedChain31 c.f j) 0 x) =
      L.comp (zero_add (0:ℤ)) (onH (c.check V) 0 x) (degreeZero j) := by
  obtain ⟨x,rfl⟩ := (exacts (mappingCone (L.post V c.f)) 0).mkQ_surjective x
  simp only [onH_cls,degreeZero,Table.comp_cls]
  exact congrArg (cls (L.hom U Z) 0) (Subtype.ext (c.check_rightClosed31 j 0 x.val))

#print axioms Test.check_rightClosed31
#print axioms Test.onH_rightClosed31
end HigherReconstruction.PointRecovery.Morita.Table
end
