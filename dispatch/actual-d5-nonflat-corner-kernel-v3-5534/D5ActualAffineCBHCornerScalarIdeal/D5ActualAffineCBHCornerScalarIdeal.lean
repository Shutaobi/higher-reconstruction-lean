import D5ActualAffineCBHIdempotentCornerScalar
import Mathlib.RingTheory.Ideal.Maps

/-! Extension of a scalar ideal and compression by the same idempotent.
No exactness or flatness hypothesis is involved. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Extending.AffinePresentation

universe u v

theorem mappedScalarIdeal_isTwoSided {R : Type u} {A : Type v}
    [CommRing R] [Ring A] [Algebra R A] (I : Ideal R) :
    (I.map (algebraMap R A)).IsTwoSided := by
  constructor
  intro x b hx
  change x ∈ Submodule.span A (Set.image (algebraMap R A) (I : Set R)) at hx
  refine Submodule.closure_induction
    (p := fun y _ => y * b ∈ I.map (algebraMap R A)) ?_ ?_ ?_ hx
  · exact Eq.mpr
      (congrArg (fun y : A => y ∈ I.map (algebraMap R A)) (zero_mul b))
      (Ideal.zero_mem (I.map (algebraMap R A)))
  · intro y z _ _ hy hz
    rw [add_mul]
    exact Ideal.add_mem _ hy hz
  · rintro a _ ⟨r, hr, rfl⟩
    change (a * algebraMap R A r) * b ∈ I.map (algebraMap R A)
    rw [mul_assoc, Algebra.commutes r b, ← mul_assoc]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ hr)

section
variable {A : Type v} [Ring A] (e : A) [Fact (e * e = e)]

private theorem scalarCorner_compress_zero : IdempotentCorner.compress e 0 = 0 := by
  apply Subtype.ext
  change (IdempotentCorner.compress e 0).val = 0
  simp [IdempotentCorner.compress_val]

private theorem scalarCorner_compress_add (a b : A) :
    IdempotentCorner.compress e (a + b) =
      IdempotentCorner.compress e a + IdempotentCorner.compress e b := by
  apply Subtype.ext
  change (IdempotentCorner.compress e (a + b)).val =
    (IdempotentCorner.compress e a).val + (IdempotentCorner.compress e b).val
  simp only [IdempotentCorner.compress_val, mul_add, add_mul]

private theorem scalarCorner_compress_fix (x : IdempotentCorner.Carrier e) :
    IdempotentCorner.compress e x.val = x := by
  apply Subtype.ext
  simp only [IdempotentCorner.compress_val, x.property.1, x.property.2]

variable {R : Type u} [CommRing R] [Algebra R A]

private theorem scalarCorner_compress_right_scalar (a : A) (r : R) :
    IdempotentCorner.compress e (a * algebraMap R A r) =
      IdempotentCorner.compress e a * algebraMap R (IdempotentCorner.Carrier e) r := by
  apply Subtype.ext
  change (IdempotentCorner.compress e (a * algebraMap R A r)).val =
    (IdempotentCorner.compress e a).val * (algebraMap R (IdempotentCorner.Carrier e) r).val
  have he : e * e = e := Fact.out
  have hs : e * (algebraMap R A r * e) = algebraMap R A r * e := by
    rw [← mul_assoc, ← Algebra.commutes r e, mul_assoc, he]
  simp only [IdempotentCorner.compress_val, IdempotentCorner.algebraMap_val, mul_assoc, hs]

theorem mappedScalarIdeal_compress (I : Ideal R) (x : A)
    (hx : x ∈ I.map (algebraMap R A)) :
    IdempotentCorner.compress e x ∈ I.map (algebraMap R (IdempotentCorner.Carrier e)) := by
  change x ∈ Submodule.span A (Set.image (algebraMap R A) (I : Set R)) at hx
  refine Submodule.closure_induction
    (p := fun y _ => IdempotentCorner.compress e y ∈
      I.map (algebraMap R (IdempotentCorner.Carrier e))) ?_ ?_ ?_ hx
  · let J : Ideal (IdempotentCorner.Carrier e) := I.map (algebraMap R (IdempotentCorner.Carrier e))
    exact Eq.mpr
      (congrArg (fun y : IdempotentCorner.Carrier e => y ∈ J) (scalarCorner_compress_zero e))
      (Ideal.zero_mem J)
  · intro y z _ _ hy hz
    rw [scalarCorner_compress_add]
    exact Ideal.add_mem _ hy hz
  · rintro a _ ⟨r, hr, rfl⟩
    change IdempotentCorner.compress e (a * algebraMap R A r) ∈
      I.map (algebraMap R (IdempotentCorner.Carrier e))
    rw [scalarCorner_compress_right_scalar]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ hr)

theorem corner_mem_mappedScalarIdeal_iff (I : Ideal R) (x : IdempotentCorner.Carrier e) :
    x ∈ I.map (algebraMap R (IdempotentCorner.Carrier e)) ↔
      x.val ∈ I.map (algebraMap R A) := by
  constructor
  · intro hx
    change x ∈ Submodule.span (IdempotentCorner.Carrier e)
      (Set.image (algebraMap R (IdempotentCorner.Carrier e)) (I : Set R)) at hx
    refine Submodule.closure_induction
      (p := fun y _ => y.val ∈ I.map (algebraMap R A)) ?_ ?_ ?_ hx
    · exact Ideal.zero_mem _
    · intro y z _ _ hy hz
      exact Ideal.add_mem _ hy hz
    · rintro a _ ⟨r, hr, rfl⟩
      change a.val * (algebraMap R (IdempotentCorner.Carrier e) r).val ∈ I.map (algebraMap R A)
      rw [IdempotentCorner.algebraMap_val, Algebra.commutes r e, ← mul_assoc]
      exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ hr)
  · intro hx
    have h := mappedScalarIdeal_compress e I x.val hx
    rwa [scalarCorner_compress_fix] at h

end

#print axioms mappedScalarIdeal_isTwoSided
#print axioms mappedScalarIdeal_compress
#print axioms corner_mem_mappedScalarIdeal_iff
end AffinePresentation
