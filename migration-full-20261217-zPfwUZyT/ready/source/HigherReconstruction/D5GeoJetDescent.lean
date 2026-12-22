import HigherReconstruction.D5GeoPrimeChains

/-!
# Descent of the jet criterion along an actual hypersurface

The equation may be non-monic and the input map need not be surjective.
The multiplier of the equation is approximated at the *same* jet order.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry

namespace Jets
variable {A B : Type*} [CommRing A] [CommRing B]
  {I : Ideal A} {J : Ideal B} {q : A →+* B}

structure Recognizes (I : Ideal A) (J : Ideal B) (q : A →+* B) : Prop where
  strict : ∀ n : ℕ, ∀ a, q a ∈ J ^ n ↔ a ∈ I ^ n
  dense : ∀ n : ℕ, ∀ b, ∃ a, b - q a ∈ J ^ n

open Height

theorem quotient_mem (a x : A) (n : ℕ) :
    Ideal.Quotient.mk (Ideal.span {a}) x ∈ (I.map (Ideal.Quotient.mk (Ideal.span {a}))) ^ n ↔
    x ∈ addOne (I^n) a := by
  rw [← Ideal.map_pow,Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective,
    add_one_mem]
  constructor
  · rintro ⟨y,hy,he⟩
    obtain ⟨r,hr⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp he.symm)
    refine ⟨r,?_⟩
    rwa [← hr,sub_sub_cancel]
  · rintro ⟨r,hr⟩
    refine ⟨_,hr,?_⟩
    rw [map_sub,map_mul,Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span
      (Set.mem_singleton a)),zero_mul,sub_zero]

theorem quotient_approx (h : Recognizes I J q) (n : ℕ) (a x : A) :
    q x ∈ addOne (J^n) (q a) ↔ x ∈ addOne (I^n) a := by
  rw [add_one_mem,add_one_mem]
  constructor
  · rintro ⟨r,hr⟩
    obtain ⟨u,hu⟩ := h.dense n r
    refine ⟨u,(h.strict n _).mp ?_⟩
    rw [map_sub,map_mul]
    have hx := Ideal.add_mem _ hr (Ideal.mul_mem_left _ (q a) hu)
    rwa [mul_sub,sub_add_sub_cancel] at hx
  · rintro ⟨u,hu⟩
    exact ⟨q u,by rw [← map_mul,← map_sub]; exact (h.strict n _).mpr hu⟩

def descend {a : A} {b : B} (e : q a = b) :
    A ⧸ Ideal.span {a} →+* B ⧸ Ideal.span {b} :=
  Ideal.Quotient.lift _ ((Ideal.Quotient.mk _).comp q) (by
    intro x hx
    obtain ⟨r,rfl⟩ := Ideal.mem_span_singleton.mp hx
    rw [RingHom.comp_apply,map_mul,e,map_mul,
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton b)),zero_mul])

theorem descend_mk {a : A} {b : B} (e : q a = b) (x : A) :
    descend e (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ (q x) := rfl

theorem quotients (h : Recognizes I J q) {a : A} {b : B} (e : q a = b) :
    Recognizes (I.map (Ideal.Quotient.mk (Ideal.span {a})))
      (J.map (Ideal.Quotient.mk (Ideal.span {b}))) (descend e) := by
  constructor
  · intro n z
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective z
    rw [descend_mk,quotient_mem,quotient_mem,← e]
    exact quotient_approx h n a x
  · intro n z
    obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨x,hx⟩ := h.dense n y
    refine ⟨Ideal.Quotient.mk _ x,?_⟩
    rw [descend_mk,← map_sub,← Ideal.map_pow]
    exact Ideal.mem_map_of_mem _ hx

end Jets

end HigherReconstruction.D5Contact.Formal.Geometry
