import HigherReconstruction.DiagonalBRTVTableTestPostTarget31
import HigherReconstruction.DiagonalBRTVIso
import HigherReconstruction.DiagonalBRTVRemap

/-! Pull a represented Yoneda cone back along a specified homotopy
equivalence on the middle object. The new first arrow is exactly f;
the new second arrow is i ∘ s, and the null-homotopy is unchanged. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Test
open DiagonalTower DiagonalTriangle
open ConeTransport
universe u v w
variable {k : Type u} [Field k] {O : Type w} {L : Table.{u,v,w} k O}
variable {X Y Y' Z : O}
variable (c : L.Test X Y' Z) (f : L.ZMap X Y 0) (s : L.ZMap Y Y' 0)

def pullMiddle31 (e : c.f = L.zcomp (zero_add 0) s f) : L.Test X Y Z where
  f := f
  i := L.zcomp (zero_add 0) c.i s
  h := c.h
  dh := by
    have he : c.f.val = L.m (zero_add 0) s.val f.val := congrArg Subtype.val e
    change (L.hom X Z).d (-1) c.h =
      L.m (zero_add 0) (L.m (zero_add 0) c.i.val s.val) f.val
    rw [c.dh,he]
    exact (L.reassoc (zero_add 0) (zero_add 0) (zero_add 0) (zero_add 0)
      c.i.val s.val f.val).symm

theorem pullMiddle_square31 (e : c.f = L.zcomp (zero_add 0) s f)
    (T : O) (n : ℤ) (x : (L.hom T X).X n) :
    (post T c.f).app n ((Chain.id (L.hom T X)).app n x) =
      (post T s).app n ((post T f).app n x) := by
  have he : c.f.val = L.m (zero_add 0) s.val f.val := congrArg Subtype.val e
  change L.m (zero_add n) c.f.val x =
    L.m (zero_add n) s.val (L.m (zero_add n) f.val x)
  rw [he]
  exact L.reassoc (zero_add 0) (zero_add n) (zero_add n) (zero_add n) s.val f.val x

def pullMiddle_remap31 (e : c.f = L.zcomp (zero_add 0) s f) (T : O) :
    Chain (mappingCone (post T f)) (mappingCone (post T c.f)) :=
  remap (post T f) (post T c.f) (Chain.id (L.hom T X)) (post T s)
    (c.pullMiddle_square31 f s e T)

theorem pullMiddle_check31 (e : c.f = L.zcomp (zero_add 0) s f)
    (T : O) (n : ℤ) (x : (mappingCone (post T f)).X n) :
    ((c.pullMiddle31 f s e).check T).app n x =
      ((c.check T).comp (c.pullMiddle_remap31 f s e T)).app n x := by
  let z : (-1:ℤ)+(n+1)=n := by omega
  change L.m (zero_add n) (L.m (zero_add 0) c.i.val s.val) x.1 + L.m z c.h x.2 =
    L.m (zero_add n) c.i.val (L.m (zero_add n) s.val x.1) + L.m z c.h x.2
  exact congrArg (fun v : (L.hom T Z).X n => v + L.m z c.h x.2)
    (L.reassoc (zero_add 0) (zero_add n) (zero_add n) (zero_add n) c.i.val s.val x.1)

theorem pullMiddle_represents31 (e : c.f = L.zcomp (zero_add 0) s f)
    (hc : c.represents) (hs : L.Invertible (degreeZero s)) :
    (c.pullMiddle31 f s e).represents := by
  intro T
  have hi : Quasi (Chain.id (L.hom T X)) := by
    apply strictIso
    intro n
    exact Function.bijective_id
  have hr : Quasi (c.pullMiddle_remap31 f s e T) :=
    remap_quasi _ _ _ _ (c.pullMiddle_square31 f s e T) hi (post_quasi_of_invertible31 s hs T)
  exact ((hc T).comp hr).congr (fun n x => (c.pullMiddle_check31 f s e T n x).symm)

#print axioms pullMiddle31
#print axioms pullMiddle_square31
#print axioms pullMiddle_check31
#print axioms pullMiddle_represents31
end HigherReconstruction.PointRecovery.Morita.Table.Test
end
