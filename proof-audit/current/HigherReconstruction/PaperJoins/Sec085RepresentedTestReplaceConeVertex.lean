import HigherReconstruction.DiagonalBRTVPost
import HigherReconstruction.DiagonalBRTVTestContractibleConeInvert31

/- Transport a represented Test through the actual replacement arrow out of
the cone vertex. The first arrow stays literal, not merely its class; the
second arrow becomes exactly that arrow composed with the original inclusion.
This is independent of chosen Gamma preimages. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table
open DiagonalRight DiagonalTower DiagonalTriangle DiagonalWeights
universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,v,w} k S}
variable {X Y Z Z' : S}
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 1300000

def Test.replaceConeVertex85 (t : L.Test X Y Z) (v : L.ZMap Z Z' 0) :
    L.Test X Y Z' where
  f := t.f
  i := L.zcomp (zero_add (0:ℤ)) v t.i
  h := L.m (zero_add (-1:ℤ)) v.val t.h
  dh := by
    change (L.hom X Z').d (-1) (L.m (zero_add (-1:ℤ)) v.val t.h) =
      L.m (zero_add (0:ℤ)) (L.m (zero_add (0:ℤ)) v.val t.i.val) t.f.val
    rw [L.leibniz, v.property, map_zero, LinearMap.zero_apply, zero_add, t.dh]
    simpa [DiagonalWeights.twist] using
      (L.reassoc (zero_add (0:ℤ)) (zero_add (0:ℤ))
        (zero_add (0:ℤ)) (zero_add (0:ℤ)) v.val t.i.val t.f.val).symm

private theorem sameConeVertexChainExt85 {C D : Cochain.{u,v} k}
    {p q : Chain C D} (h : ∀ n, p.app n = q.app n) : p = q := by
  rcases p with ⟨p,hp⟩
  rcases q with ⟨q,hq⟩
  have e : p = q := funext h
  subst q
  rfl

private theorem sameConeVertexCheck85
    (t : L.Test X Y Z) (v : L.ZMap Z Z' 0) (W : S) :
    (t.replaceConeVertex85 v).check W = (L.post W v).comp (t.check W) := by
  apply sameConeVertexChainExt85
  intro n
  apply LinearMap.ext
  intro x
  let e : (-1:ℤ)+(n+1)=n := by omega
  change L.m (zero_add n) (L.m (zero_add (0:ℤ)) v.val t.i.val) x.1 +
      L.m e (L.m (zero_add (-1:ℤ)) v.val t.h) x.2 =
    L.m (zero_add n) v.val
      (L.m (zero_add n) t.i.val x.1 + L.m e t.h x.2)
  rw [map_add]
  exact congrArg₂ HAdd.hAdd
    (L.reassoc (zero_add (0:ℤ)) (zero_add n) (zero_add n) (zero_add n) v.val t.i.val x.1)
    (L.reassoc (zero_add (-1:ℤ)) e e (zero_add n) v.val t.h x.2)

theorem Test.replaceConeVertexRepresents85
    (t : L.Test X Y Z) (ht : t.represents) (m : L.Match Z Z') :
    (t.replaceConeVertex85 m.f).represents := by
  intro W
  rw [sameConeVertexCheck85]
  exact (m.post_quasi W).comp (ht W)

#print axioms Test.replaceConeVertex85
#print axioms Test.replaceConeVertexRepresents85
end HigherReconstruction.PointRecovery.Morita.Table
end
