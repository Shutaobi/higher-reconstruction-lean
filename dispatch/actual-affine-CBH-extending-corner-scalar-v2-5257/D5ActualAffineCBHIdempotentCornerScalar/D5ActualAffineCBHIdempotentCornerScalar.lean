import D5ActualAffineCBHIdempotentCornerRing
import Mathlib.Algebra.Algebra.Basic

/-! The scalar homomorphism of an actual noncommutative corner
is a ↦ (algebraMap a) p. Its unit is p. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Extending.AffinePresentation.IdempotentCorner

universe u v
variable {A : Type u} [Ring A] (p : A) [hp : Fact (p * p = p)]
variable (R : Type v) [CommRing R] [Algebra R A]

theorem compress_algebraMap_val (a : R) :
    (compress p (algebraMap R A a)).val = algebraMap R A a * p := by
  rw [compress_val, ← Algebra.commutes a p, mul_assoc, hp.out]

def scalar : R →+* Carrier p where
  toFun a := compress p (algebraMap R A a)
  map_zero' := by
    apply Subtype.ext
    change (compress p (algebraMap R A 0)).val = 0
    rw [compress_algebraMap_val, map_zero, zero_mul]
  map_one' := by
    apply Subtype.ext
    change (compress p (algebraMap R A 1)).val = p
    rw [compress_algebraMap_val, map_one, one_mul]
  map_add' a b := by
    apply Subtype.ext
    change (compress p (algebraMap R A (a + b))).val =
      (compress p (algebraMap R A a)).val + (compress p (algebraMap R A b)).val
    rw [compress_algebraMap_val p R (a + b), compress_algebraMap_val p R a,
      compress_algebraMap_val p R b, map_add, add_mul]
  map_mul' a b := by
    apply Subtype.ext
    change (compress p (algebraMap R A (a * b))).val =
      ((compress p (algebraMap R A a)) * (compress p (algebraMap R A b))).val
    rw [mul_val, compress_algebraMap_val p R (a * b), compress_algebraMap_val p R a,
      compress_algebraMap_val p R b, map_mul]
    symm
    calc
      (algebraMap R A a * p) * (algebraMap R A b * p) =
          algebraMap R A a * (p * (algebraMap R A b * p)) := mul_assoc _ _ _
      _ = algebraMap R A a * (algebraMap R A b * (p * p)) := by
        rw [Algebra.left_comm p b p]
      _ = (algebraMap R A a * algebraMap R A b) * p := by rw [hp.out, mul_assoc]

theorem scalar_val (a : R) : (scalar p R a).val = algebraMap R A a * p :=
  compress_algebraMap_val p R a

theorem scalar_commutes (a : R) (x : Carrier p) : scalar p R a * x = x * scalar p R a := by
  apply Subtype.ext
  simp only [mul_val, scalar_val]
  calc
    (algebraMap R A a * p) * x.val = algebraMap R A a * x.val := by rw [mul_assoc, x.property.1]
    _ = x.val * algebraMap R A a := Algebra.commutes a x.val
    _ = x.val * (algebraMap R A a * p) := by
      rw [Algebra.left_comm x.val a p, x.property.2, Algebra.commutes a x.val]

instance : Algebra R (Carrier p) :=
  (scalar p R).toAlgebra' (scalar_commutes p R)

theorem algebraMap_val (a : R) : (algebraMap R (Carrier p) a).val = algebraMap R A a * p :=
  scalar_val p R a

#print axioms compress_algebraMap_val
#print axioms scalar
#print axioms scalar_commutes
#print axioms algebraMap_val
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Extending.AffinePresentation.IdempotentCorner
