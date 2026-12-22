import HigherReconstruction.FRPresent

/-!
# Deleting a marked vertex: the literal span of sandwiches is a two-sided ideal
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Deleted
open Edge
universe u
variable {K B : Type u} [Field K] [Ring B] [Algebra K B]


def pieces (K : Type u) [Field K] [Algebra K B] (e : B) : Submodule K B :=
  Submodule.span K {z | ∃ a b : B, a * e * b = z}

theorem piece (K : Type u) [Field K] [Algebra K B] (e a b : B) : a * e * b ∈ pieces K e :=
  Submodule.subset_span ⟨a,b,rfl⟩

def through (K : Type u) [Field K] [Algebra K B] (e : B) : Ideal B where
  carrier := pieces K e
  zero_mem' := (pieces K e).zero_mem
  add_mem' := (pieces K e).add_mem
  smul_mem' c x hx := by
    change c*x ∈ pieces K e
    change x ∈ pieces K e at hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨a,b,rfl⟩
      rw [←mul_assoc,←mul_assoc]
      exact piece K _ _ _
    · rw [mul_zero];exact (pieces K e).zero_mem
    · intro x y _ _ hx hy;rw [mul_add];exact (pieces K e).add_mem hx hy
    · intro k x _ hx;rw [mul_smul_comm];exact (pieces K e).smul_mem k hx

instance (e : B) : (through K e).IsTwoSided where
  mul_mem_of_left := by
    intro x c hx
    change x*c ∈ pieces K e
    change x ∈ pieces K e at hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨a,b,rfl⟩
      rw [mul_assoc]
      exact piece K _ _ _
    · rw [zero_mul];exact (pieces K e).zero_mem
    · intro x y _ _ hx hy;rw [add_mul];exact (pieces K e).add_mem hx hy
    · intro k x _ hx;rw [smul_mul_assoc];exact (pieces K e).smul_mem k hx

abbrev RingAt (K : Type u) [Field K] [Algebra K B] (e : B) := B ⧸ through K e

def out (K : Type u) [Field K] [Algebra K B] (e : B) : B →ₐ[K] RingAt K e :=
  Ideal.Quotient.mkₐ K _

theorem kill (K : Type u) [Field K] [Algebra K B] (e : B) : out K e e = 0 := by
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  change e ∈ pieces K e
  simpa only [one_mul,mul_one] using piece K e 1 1

variable {T : Type u} [Ring T] [Algebra K T]

theorem annihilate {e : B} (f : B →ₐ[K] T) (h : f e = 0) (x : B) (hx : x ∈ through K e) :
    f x = 0 := by
  change x ∈ pieces K e at hx
  refine Submodule.span_induction ?_ (map_zero f) ?_ ?_ hx
  · rintro _ ⟨a,b,rfl⟩;rw [map_mul,map_mul,h,mul_zero,zero_mul]
  · intro x y _ _ hx hy;rw [map_add,hx,hy,zero_add]
  · intro k x _ hx;rw [map_smul,hx,smul_zero]

theorem right_onto (K : Type u) [Field K] [Algebra K B] (e : B) :
    Function.Surjective (out K e) := Ideal.Quotient.mk_surjective

#print axioms through
#print axioms kill
#print axioms annihilate
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Deleted

