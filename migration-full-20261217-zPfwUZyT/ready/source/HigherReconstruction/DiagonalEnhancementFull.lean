import HigherReconstruction.DiagonalMoritaTransport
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

/-- Full labelled dg subcategory, including the case of repeated labels. -/
def full (L : Table.{u,v,w} k S) (f : J → S) : Table.{u,v,b} k J where
  hom i j := L.hom (f i) (f j)
  id a := L.id (f a)
  m := L.m
  closed i := L.closed (f i)
  unit := L.unit
  assoc := L.assoc
  leibniz := L.leibniz

theorem full_comp (L : Table.{u,v,w} k S) (f : J → S) (g : K → J) :
    (L.full f).full g = L.full (f ∘ g) := rfl

theorem full_id (L : Table.{u,v,w} k S) : L.full _root_.id = L := rfl

variable {N : Table.{u,v,w} k S}

def Arrow.restrict (F : L.Arrow N) (g : J → S) :
    (L.full g).Arrow (N.full g) where
  f i j := F.f (g i) (g j)
  one i := F.one (g i)
  mul := F.mul
  quasi i j := F.quasi (g i) (g j)

theorem Path.restrict (F : L.Path N) (g : J → S) :
    (L.full g).Path (N.full g) := by
  induction F with
  | right A => exact .right (A.restrict g)
  | symm _ ih => exact .symm ih
  | trans _ _ ih jh => exact .trans ih jh

def identity (L : Table.{u,v,w} k S) : L.Arrow L where
  f i j := Chain.id _
  one _ := rfl
  mul _ _ _ := rfl
  quasi _ _ := ⟨fun _ y h => ⟨y,h,0,by rw [map_zero,add_zero];rfl⟩,fun _ _ _ h => h⟩

theorem Path.refl (L : Table.{u,v,w} k S) : L.Path L :=
  .right L.identity

/-- Quasi-fully faithful dg functor, before any identification of objects. -/
structure Embedding (L : Table.{u,v,w} k S) (M : Table.{u,v,a} k T) where
  obj : S → T
  arrow : L.Arrow (M.full obj)

theorem Embedding.path (F : L.Embedding M) (g : J → S) :
    (L.full g).Path (M.full (F.obj ∘ g)) :=
  .right (F.arrow.restrict g)

#print axioms full
#print axioms Path.restrict
#print axioms Embedding.path
end Table
end HigherReconstruction.PointRecovery.Morita
end
