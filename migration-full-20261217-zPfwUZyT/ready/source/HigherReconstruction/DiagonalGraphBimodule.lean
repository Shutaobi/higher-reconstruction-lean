import HigherReconstruction.DiagonalGraphSingleton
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


namespace Embedding
variable {F G : L.Embedding M}

/-- Isomorphism of the actual two graph bimodules, with the source
algebra acting by postcomposition and the target on the right. -/
structure GraphIso (F G : L.Embedding M) where
  f : ∀ (b : T) (a : S), Chain (M.hom b (F.obj a)) (M.hom b (G.obj a))
  g : ∀ (b : T) (a : S), Chain (M.hom b (G.obj a)) (M.hom b (F.obj a))
  gf : ∀ b a n x, (g b a).app n ((f b a).app n x) = x
  fg : ∀ b a n x, (f b a).app n ((g b a).app n x) = x
  left : ∀ {a c b p q n} (e : p+q=n) (x : (L.hom a c).X p) (z : (M.hom b (F.obj a)).X q),
    (f b c).app n (M.m e (F.push a c p x) z) = M.m e (G.push a c p x) ((f b a).app q z)
  right : ∀ {a b c p q n} (e : p+q=n) (x : (M.hom b (F.obj a)).X p) (z : (M.hom c b).X q),
    (f c a).app n (M.m e x z) = M.m e ((f b a).app p x) z

namespace Iso
variable (e : F.Iso G)

def bimodule : F.GraphIso G where
  f b a := post b (e.send a)
  g b a := post b (e.back a)
  gf b a n x := by
    change M.m (zero_add n) (e.back a).val (M.m (zero_add n) (e.send a).val x) = x
    rw [← M.reassoc (zero_add 0) (zero_add n) (zero_add n) (zero_add n),e.l,(M.unit x).1]
  fg b a n x := by
    change M.m (zero_add n) (e.send a).val (M.m (zero_add n) (e.back a).val x) = x
    rw [← M.reassoc (zero_add 0) (zero_add n) (zero_add n) (zero_add n),e.r,(M.unit x).1]
  left {a c b p q n} d x z := by
    change M.m (zero_add n) (e.send c).val (M.m d (F.push a c p x) z) =
      M.m d (G.push a c p x) (M.m (zero_add q) (e.send a).val z)
    rw [← M.reassoc (zero_add p) d d (zero_add n),e.comm,M.reassoc (add_zero p) d (zero_add q) d]
  right {a b c p q n} d x z :=
    (M.reassoc (zero_add p) d d (zero_add n) (e.send a).val x z).symm

#print axioms bimodule
end Iso
end Embedding
end Table
end HigherReconstruction.PointRecovery.Morita
end
