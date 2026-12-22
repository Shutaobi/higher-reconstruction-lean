import HigherReconstruction.DiagonalGraphTable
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


def single (A : DiagonalDGA.Algebra.{u,v} k) : Table.{u,v,0} k Unit where
  hom _ _ := A.c
  id _ := A.u
  m := A.m
  closed _ := A.du
  unit := A.unit
  assoc := A.assoc
  leibniz := A.leibniz

namespace Embedding
variable {N : Table.{u,v,b} k J}

def singleAt (x : S) (A : DiagonalDGA.Algebra.{u,v} k)
    (f : Morphism (RingHom.id k) A (L.atLabel x)) (q : Quasi f.f) :
    (Table.single A).Embedding L where
  obj _ := x
  arrow := {
    f _ _ := f.f
    one _ := f.one
    mul e x y := f.mul e x y
    quasi _ _ := q }

def combine (F : L.Embedding M) (G : M.Embedding N) : L.Embedding N where
  obj := G.obj ∘ F.obj
  arrow := {
    f i j := (G.arrow.f (F.obj i) (F.obj j)).comp (F.arrow.f i j)
    one i := by
      change (G.arrow.f _ _).app 0 ((F.arrow.f _ _).app 0 (L.id i)) = _
      rw [F.arrow.one]
      exact G.arrow.one _
    mul {a b c p q n} e x y := by
      exact (congrArg ((G.arrow.f (F.obj a) (F.obj c)).app n) (F.arrow.mul e x y)).trans
        (G.arrow.mul e ((F.arrow.f b c).app p x) ((F.arrow.f a b).app q y))
    quasi i j := (G.arrow.quasi _ _).comp (F.arrow.quasi i j) }

def push (F : L.Embedding M) (i j : S) (n : ℤ) :
    (L.hom i j).X n →ₗ[k] (M.hom (F.obj i) (F.obj j)).X n := (F.arrow.f i j).app n

/-- A strict dg natural isomorphism: automatically gives an
isomorphism of graph bimodules before passing to the derived category. -/
structure Iso (F G : L.Embedding M) where
  send : ∀ i, M.ZMap (F.obj i) (G.obj i) 0
  back : ∀ i, M.ZMap (G.obj i) (F.obj i) 0
  l : ∀ i, M.m (zero_add 0) (back i).val (send i).val = M.id (F.obj i)
  r : ∀ i, M.m (zero_add 0) (send i).val (back i).val = M.id (G.obj i)
  comm : ∀ i j n (x : (L.hom i j).X n),
    M.m (zero_add n) (send j).val (F.push i j n x) =
      M.m (add_zero n) (G.push i j n x) (send i).val

#print axioms singleAt
#print axioms combine
#check Iso
end Embedding
end Table
end HigherReconstruction.PointRecovery.Morita
end
