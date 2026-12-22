import HigherReconstruction.DiagonalPointHZeroMap
import HigherReconstruction.HHBarCharUpperSpan
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita
open Characteristic.Upper DiagonalRight DiagonalTower DiagonalCurved DiagonalWeights
  FormalDiagonalHessian DiagonalEnriched DiagonalDGA
open DiagonalClasses (cycles cls cls_eq cls_pick pick congr_two exacts onCycles onH onH_bij onH_cls)
universe u v w
variable {k : Type u} [Field k] {S : Type w} {i j n : ℤ}
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 100000

/-- Full dg subcategory on a labelled family. Labels may repeat. All
arrow complexes and the complete graded composition law are retained. -/
structure Table (k : Type u) [Field k] (S : Type w) where
  hom : S → S → Cochain.{u,v} k
  id : ∀ a, (hom a a).X 0
  m : ∀ {a b c : S} {i j n : ℤ}, i+j=n →
    (hom b c).X i →ₗ[k] (hom a b).X j →ₗ[k] (hom a c).X n
  closed : ∀ a, (hom a a).d 0 (id a) = 0
  unit : ∀ {a b : S} {p : ℤ} (x : (hom a b).X p),
    m (zero_add p) (id b) x = x ∧ m (add_zero p) x (id a) = x
  assoc : ∀ {a b c d : S} {p q r n t : ℤ} (e : p+q=n) (h : n+r=t)
    (x : (hom c d).X p) (y : (hom b c).X q) (z : (hom a b).X r),
    m h (m e x y) z = m (show p+(q+r)=t by omega) x (m rfl y z)
  leibniz : ∀ {a b c : S} {p q n : ℤ} (e : p+q=n)
    (x : (hom b c).X p) (y : (hom a b).X q),
    (hom a c).d n (m e x y) = m (show p+1+q=n+1 by omega) ((hom b c).d p x) y +
      twist p (m (show p+(q+1)=n+1 by omega) x ((hom a b).d q y))

namespace Table
variable (L M : Table.{u,v,w} k S)

def atLabel (a : S) : DiagonalDGA.Algebra.{u,v} k where
  c := L.hom a a
  u := L.id a
  m := L.m
  du := L.closed a
  unit := L.unit
  assoc := L.assoc
  leibniz := L.leibniz

/-- A strict identity-on-labels dg functor, quasi-fully faithful.
At no point do we assume a map out of the target primitive algebra. -/
structure Arrow where
  f : ∀ a b, Chain (L.hom a b) (M.hom a b)
  one : ∀ a, (f a a).app 0 (L.id a) = M.id a
  mul : ∀ {a b c : S} {p q n : ℤ} (e : p+q=n)
    (x : (L.hom b c).X p) (y : (L.hom a b).X q),
    (f a c).app n (L.m e x y) = M.m e ((f b c).app p x) ((f a b).app q y)
  quasi : ∀ a b, Quasi (f a b)

variable {L M}

def Arrow.algebra (F : L.Arrow M) (a : S) :
    Morphism (RingHom.id k) (L.atLabel a) (M.atLabel a) where
  f := F.f a a
  one := F.one a
  mul := F.mul

theorem Arrow.checked (F : L.Arrow M) (a : S) : Quasi (F.algebra a).f := F.quasi a a

#print axioms atLabel
#print axioms Arrow.checked
end Table
end HigherReconstruction.PointRecovery.Morita
end
