import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Tactic.Ring

/-! Literal writes in the principal polynomial quotient by X^2+C q.
This is quotient arithmetic in the fixed X, without a choice of a
square root or a different quadratic algebra. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open Polynomial
universe u
variable {B : Type u} [CommRing B]

def monicQuadraticRel (q : B) : Polynomial B := X ^ 2 + C q

def monicQuadraticIdeal (q : B) : Ideal (Polynomial B) :=
  Ideal.span {monicQuadraticRel q}

abbrev MonicQuadraticQuot (q : B) := Polynomial B ⧸ monicQuadraticIdeal q

def monicQuadraticLinear (q a b : B) : MonicQuadraticQuot q :=
  Ideal.Quotient.mk _ (C a + C b * X)

theorem monicQuadratic_X_sq (q : B) :
    (Ideal.Quotient.mk (monicQuadraticIdeal q) X) ^ 2 =
      -Ideal.Quotient.mk (monicQuadraticIdeal q) (C q) := by
  have h : Ideal.Quotient.mk (monicQuadraticIdeal q) (monicQuadraticRel q) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  apply eq_neg_of_add_eq_zero_left
  simpa only [monicQuadraticRel, map_add, map_pow] using h

theorem monicQuadraticLinear_add (q a b c d : B) :
    monicQuadraticLinear q a b + monicQuadraticLinear q c d =
      monicQuadraticLinear q (a + c) (b + d) := by
  let f : Polynomial B →+* MonicQuadraticQuot q := Ideal.Quotient.mk _
  let g : B →+* MonicQuadraticQuot q := f.comp C
  let x : MonicQuadraticQuot q := f X
  have hg (a' b' : B) : monicQuadraticLinear q a' b' = g a' + g b' * x := by
    change f (C a' + C b' * X) = f (C a') + f (C b') * f X
    rw [map_add, map_mul]
  simp only [hg, map_add]
  ring

theorem monicQuadraticLinear_mul (q a b c d : B) :
    monicQuadraticLinear q a b * monicQuadraticLinear q c d =
      monicQuadraticLinear q (a * c - q * b * d) (a * d + b * c) := by
  let f : Polynomial B →+* MonicQuadraticQuot q := Ideal.Quotient.mk _
  let g : B →+* MonicQuadraticQuot q := f.comp C
  let x : MonicQuadraticQuot q := f X
  have hs : x ^ 2 = -g q := monicQuadratic_X_sq q
  have hg (a' b' : B) : monicQuadraticLinear q a' b' = g a' + g b' * x := by
    change f (C a' + C b' * X) = f (C a') + f (C b') * f X
    rw [map_add, map_mul]
  simp only [hg, map_add, map_mul, map_sub]
  calc
    (g a + g b * x) * (g c + g d * x) =
        g a * g c + (g a * g d + g b * g c) * x + g b * g d * x ^ 2 := by ring
    _ = g a * g c - g q * g b * g d + (g a * g d + g b * g c) * x := by
      rw [hs]
      ring

#print axioms monicQuadratic_X_sq
#print axioms monicQuadraticLinear_add
#print axioms monicQuadraticLinear_mul
end HigherReconstruction.D5ActualAffine
end
