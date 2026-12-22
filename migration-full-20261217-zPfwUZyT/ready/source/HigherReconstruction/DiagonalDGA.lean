import HigherReconstruction.DiagonalEnrichedPre
import HigherReconstruction.DiagonalCoordinateFrame

/-!
# Integer-graded dg algebras, possibly over different scalar rings

The source convention is a right module over a single-object dg
category. A homomorphism into an R-linear algebra is taken over k
after restricting its complex, not by incorrectly making both
period maps R-linear.
-/
namespace HigherReconstruction.DiagonalDGA
noncomputable section
open DiagonalWeights DiagonalTower DiagonalRight DiagonalTensor DiagonalEnriched
universe u v w
variable {k : Type u} [Field k] {R : Type v} [CommRing R]

structure Algebra (R : Type v) [CommRing R] where
  c : Cochain.{v,w} R
  u : c.X 0
  m : ∀ {p q n : ℤ}, p+q=n → c.X p →ₗ[R] c.X q →ₗ[R] c.X n
  du : c.d 0 u = 0
  unit : ∀ {p : ℤ} (x : c.X p), m (zero_add p) u x = x ∧ m (add_zero p) x u = x
  assoc : ∀ {p q r n t : ℤ} (e : p+q=n) (d : n+r=t) (x : c.X p) (y : c.X q) (z : c.X r),
    m d (m e x y) z = m (show p+(q+r)=t by omega) x (m rfl y z)
  leibniz : ∀ {p q n : ℤ} (e : p+q=n) (x : c.X p) (y : c.X q),
    c.d n (m e x y) = m (show p+1+q=n+1 by omega) (c.d p x) y +
      twist p (m (show p+(q+1)=n+1 by omega) x (c.d q y))

def Algebra.source (A : Algebra.{v,w} R) : Source.{v,w,0} R where
  Obj := Unit
  arrows _ _ := A.c
  unit _ := A.u
  mul _ _ x y := A.m rfl x y

variable (φ : k →+* R) (A : Algebra.{u,w} k) (L : Algebra.{v,w} R)
structure Morphism where
  f : Chain A.c (DiagonalTensor.forget φ L.c)
  one : f.app 0 A.u = L.u
  mul : ∀ {p q n : ℤ} (e : p+q=n) (x : A.c.X p) (y : A.c.X q),
    f.app n (A.m e x y) = L.m e (f.app p x) (f.app q y)

#print axioms Algebra.source
end
end HigherReconstruction.DiagonalDGA
