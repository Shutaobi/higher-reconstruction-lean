import Mathlib.Algebra.Ring.Subring.Basic

/-! The genuine noncommutative corner of an idempotent. Its unit
is the idempotent, not the unit of the ambient ring. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Extending.AffinePresentation.IdempotentCorner

universe u
variable {A : Type u} [Ring A] (p : A)

def support : AddSubgroup A where
  carrier := {x | p * x = x ∧ x * p = x}
  zero_mem' := by exact ⟨mul_zero _, zero_mul _⟩
  add_mem' := by
    intro x y hx hy
    exact ⟨by rw [mul_add, hx.1, hy.1], by rw [add_mul, hx.2, hy.2]⟩
  neg_mem' := by
    intro x hx
    exact ⟨by rw [mul_neg, hx.1], by rw [neg_mul, hx.2]⟩

def Carrier := ↥(support p)

instance : AddCommGroup (Carrier p) :=
  inferInstanceAs (AddCommGroup ↥(support p))

variable [hp : Fact (p * p = p)]

instance : Ring (Carrier p) where
  __ := inferInstanceAs (AddCommGroup (Carrier p))
  mul x y := ⟨x.val * y.val, ⟨by rw [← mul_assoc, x.property.1], by rw [mul_assoc, y.property.2]⟩⟩
  one := ⟨p, ⟨hp.out, hp.out⟩⟩
  mul_assoc x y z := Subtype.ext (mul_assoc x.val y.val z.val)
  zero_mul x := Subtype.ext (zero_mul x.val)
  mul_zero x := Subtype.ext (mul_zero x.val)
  one_mul x := Subtype.ext x.property.1
  mul_one x := Subtype.ext x.property.2
  left_distrib x y z := Subtype.ext (mul_add x.val y.val z.val)
  right_distrib x y z := Subtype.ext (add_mul x.val y.val z.val)

theorem one_val : (1 : Carrier p).val = p := rfl
theorem mul_val (x y : Carrier p) : (x * y).val = x.val * y.val := rfl

def compress (x : A) : Carrier p := by
  refine ⟨p * x * p, ?_, ?_⟩
  · calc
      p * (p * x * p) = (p * p) * x * p := by simp only [mul_assoc]
      _ = p * x * p := by rw [hp.out]
  · rw [mul_assoc (p * x) p p, hp.out]

theorem compress_val (x : A) : (compress p x).val = p * x * p := rfl

theorem compress_section (x : Carrier p) : compress p x.val = x := by
  apply Subtype.ext
  change p * x.val * p = x.val
  rw [x.property.1, x.property.2]

theorem compress_surjective : Function.Surjective (compress p) :=
  fun x => ⟨x.val, compress_section p x⟩

#print axioms one_val
#print axioms mul_val
#print axioms compress_val
#print axioms compress_section
#print axioms compress_surjective
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Extending.AffinePresentation.IdempotentCorner
