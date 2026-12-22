import HigherReconstruction.DiagonalEnvelopeSubalgebra

/-! # Compatible DG actions in the unsigned left-right convention -/
namespace HigherReconstruction.DiagonalOrdinary
noncomputable section
open DiagonalRight DiagonalTower DiagonalTensor DiagonalDGA DiagonalWeights
open FormalDiagonalHessian
open scoped Classical
universe u v w
variable {k : Type u} [Field k] {I : Type v} [Fintype I] {p q n t : ℤ}

structure Biaction (A : DiagonalDGA.Algebra.{u,w} k) (P : Cochain.{u,w} k) where
  left : ∀ {p q n : ℤ}, p+q=n → A.c.X p →ₗ[k] P.X q →ₗ[k] P.X n
  right : ∀ {p q n : ℤ}, p+q=n → P.X p →ₗ[k] A.c.X q →ₗ[k] P.X n
  unit : ∀ {p : ℤ} (x : P.X p), left (zero_add p) A.u x = x ∧ right (add_zero p) x A.u = x
  assocLeft : ∀ {p q r n t : ℤ} (e : p+q=n) (d : n+r=t) (x : A.c.X p) (y : A.c.X q) (z : P.X r),
    left d (A.m e x y) z = left (show p+(q+r)=t by omega) x (left rfl y z)
  assocRight : ∀ {p q r n t : ℤ} (e : p+q=n) (d : n+r=t) (x : P.X p) (y : A.c.X q) (z : A.c.X r),
    right d (right e x y) z = right (show p+(q+r)=t by omega) x (A.m rfl y z)
  commute : ∀ {p q r n t : ℤ} (e : p+q=n) (d : n+r=t) (x : A.c.X p) (y : P.X q) (z : A.c.X r),
    right d (left e x y) z = left (show p+(q+r)=t by omega) x (right rfl y z)
  leibnizLeft : ∀ {p q n : ℤ} (e : p+q=n) (x : A.c.X p) (y : P.X q),
    P.d n (left e x y) = left (show p+1+q=n+1 by omega) (A.c.d p x) y +
      twist p (left (show p+(q+1)=n+1 by omega) x (P.d q y))
  leibnizRight : ∀ {p q n : ℤ} (e : p+q=n) (x : P.X p) (y : A.c.X q),
    P.d n (right e x y) = right (show p+1+q=n+1 by omega) (P.d p x) y +
      twist p (right (show p+(q+1)=n+1 by omega) x (A.c.d q y))

#print axioms Biaction
end
end HigherReconstruction.DiagonalOrdinary
