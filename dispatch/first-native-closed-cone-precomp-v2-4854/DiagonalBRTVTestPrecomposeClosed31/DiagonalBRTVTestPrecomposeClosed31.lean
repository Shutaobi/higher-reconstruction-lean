import HigherReconstruction.DiagonalBRTVMappingConePrecompQuasi31
import HigherReconstruction.DiagonalBRTVTest
import HigherReconstruction.DiagonalTransportTower

/-! Precompose the actual first arrow of a Test by a closed
homotopy equivalence. The check is obtained by the genuine
identity/postcomposition comparison of mapping cone chains. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table
open DiagonalTower (Chain Quasi)
open DiagonalTriangle (mappingCone conePrecompChain31 conePrecompChain_quasi31)
universe u v w
variable {k : Type u} [Field k] {S : Type w}
variable {L : Table.{u,v,w} k S} {U X Y Z : S}

private theorem chain_eq_of_apps31 {C D : DiagonalTower.Cochain.{u,v} k}
    {p q : Chain C D} (h : ∀ n, p.app n = q.app n) : p = q := by
  rcases p with ⟨p,hp⟩
  rcases q with ⟨q,hq⟩
  have e : p = q := funext h
  subst q
  rfl

private theorem post_zcomp_app_eq31 (f : L.ZMap X Y 0) (u : L.ZMap U X 0) (W : S) (n : ℤ)
    (x : (L.hom W U).X n) :
    (L.post W (L.zcomp (zero_add (0:ℤ)) f u)).app n x =
      (L.post W f).app n ((L.post W u).app n x) :=
  L.reassoc (zero_add (0:ℤ)) (zero_add n) (zero_add n) (zero_add n) f.val u.val x

def Test.precomposeClosed31 (c : L.Test X Y Z) (u : L.ZMap U X 0) : L.Test U Y Z where
  f := L.zcomp (zero_add (0:ℤ)) c.f u
  i := c.i
  h := L.m (add_zero (-1:ℤ)) c.h u.val
  dh := by
    have hz : DiagonalWeights.twist (-1) (0 : (L.hom U Z).X 0) = 0 := by
      simp [DiagonalWeights.twist]
    change (L.hom U Z).d (-1) (L.m (add_zero (-1:ℤ)) c.h u.val) =
      L.m (zero_add (0:ℤ)) c.i.val (L.m (zero_add (0:ℤ)) c.f.val u.val)
    rw [L.leibniz,c.dh,show (L.hom U X).d 0 u.val = 0 from u.property,map_zero,hz,add_zero]
    exact L.reassoc (zero_add (0:ℤ)) (zero_add (0:ℤ)) (zero_add (0:ℤ)) (zero_add (0:ℤ)) c.i.val c.f.val u.val

def Test.precomposeClosedCheckSource31 (c : L.Test X Y Z) (u : L.ZMap U X 0) (W : S) :
    Chain (mappingCone (L.post W (c.precomposeClosed31 u).f)) (mappingCone (L.post W c.f)) :=
  conePrecompChain31 (L.post W u) (L.post W c.f) (L.post W (c.precomposeClosed31 u).f)
    (post_zcomp_app_eq31 c.f u W)

theorem Test.precomposeClosed_check31 (c : L.Test X Y Z) (u : L.ZMap U X 0) (W : S) :
    (c.precomposeClosed31 u).check W = (c.check W).comp (c.precomposeClosedCheckSource31 u W) := by
  apply chain_eq_of_apps31
  intro n
  apply LinearMap.ext
  intro x
  let q : (-1:ℤ)+(n+1)=n := by omega
  change L.m (zero_add n) c.i.val x.1 + L.m q (L.m (add_zero (-1:ℤ)) c.h u.val) x.2 =
    L.m (zero_add n) c.i.val x.1 + L.m q c.h (L.m (zero_add (n+1)) u.val x.2)
  exact congrArg (fun z => L.m (zero_add n) c.i.val x.1+z)
    (L.reassoc (add_zero (-1:ℤ)) q (zero_add (n+1)) q c.h u.val x.2)

theorem Test.precomposeClosed_represents31 (c : L.Test X Y Z) (hc : c.represents)
    (m : L.Match U X) : (c.precomposeClosed31 m.f).represents := by
  intro W
  rw [c.precomposeClosed_check31 m.f W]
  refine (hc W).comp ?_
  exact conePrecompChain_quasi31 (L.post W m.f) (L.post W c.f) _ _
    (m.post_quasi W)

#print axioms Test.precomposeClosed31
#print axioms Test.precomposeClosed_check31
#print axioms Test.precomposeClosed_represents31
end HigherReconstruction.PointRecovery.Morita.Table
end
