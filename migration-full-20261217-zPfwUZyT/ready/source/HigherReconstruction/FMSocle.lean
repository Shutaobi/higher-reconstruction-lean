import HigherReconstruction.FLParameter

/-!
# Regular pairs rule out a socle after a principal cut
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Height
open IsLocalRing FiniteQuotient FiniteQuotient.Recognition
open FiniteQuotient.Recognition.Periodic FiniteQuotient.Recognition.Periodic.Depth
open scoped Classical
universe u
variable {S R M : Type u} [CommRing S] [CommRing R] [AddCommGroup M] [Module S M]



namespace Koszul
variable [IsDomain S] {x y z f a : S}

theorem partial_relation (hx : x ≠ 0) (hy : NZ (Ideal.span {x}) y)
    {u v : S} (e : y*u=x*v) : ∃ b : S, u = x*b ∧ v = y*b := by
  have hu : y*u ∈ Ideal.span {x} := Ideal.mem_span_singleton.mpr ⟨v,e⟩
  obtain ⟨b,rfl⟩ := Ideal.mem_span_singleton.mp (hy _ hu)
  exact ⟨b,rfl,mul_left_cancel₀ hx (e.symm.trans (mul_left_comm ..))⟩

theorem principal (hx : x ≠ 0) (hy : NZ (Ideal.span {x}) y) (hf : f ≠ 0)
    {g : S} (h₁ : x*g ∈ Ideal.span {f}) (h₂ : y*g ∈ Ideal.span {f}) : g ∈ Ideal.span {f} := by
  obtain ⟨u,hu⟩ := Ideal.mem_span_singleton.mp h₁
  obtain ⟨v,hv⟩ := Ideal.mem_span_singleton.mp h₂
  have e : y*u=x*v := by
    apply mul_left_cancel₀ hf
    rw [mul_left_comm f y,←hu,mul_left_comm f x,←hv,mul_left_comm]
  obtain ⟨b,rfl,_⟩ := partial_relation hx hy e
  exact Ideal.mem_span_singleton.mpr ⟨b,mul_left_cancel₀ hx (hu.trans (mul_left_comm ..))⟩

omit [IsDomain S] in
theorem pair_mem {g : S} :
    g ∈ addOne (Ideal.span {f}) a ↔ ∃ u v, g = f*u + a*v := by
  rw [add_one_mem]
  constructor
  · rintro ⟨v,hv⟩
    obtain ⟨u,hu⟩ := Ideal.mem_span_singleton.mp hv
    exact ⟨u,v,sub_eq_iff_eq_add.mp hu⟩
  · rintro ⟨u,v,rfl⟩
    exact ⟨v,Ideal.mem_span_singleton.mpr ⟨u,add_sub_cancel_right ..⟩⟩

omit [IsDomain S] in
theorem determinant (ha : NZ (Ideal.span {f}) a) {g u v r s : S}
    (e : x*g = f*u+a*v) (h : y*g = f*r+a*s) :
    ∃ t, x*s-y*v = f*t := by
  have he : a * (x*s-y*v) = f * (y*u-x*r) := by
    have hx : a*v = x*g-f*u := eq_sub_of_add_eq' e.symm
    have hy : a*s = y*g-f*r := eq_sub_of_add_eq' h.symm
    rw [mul_sub,mul_left_comm a x,mul_left_comm a y,hx,hy]
    ring
  exact Ideal.mem_span_singleton.mp (ha _ (Ideal.mem_span_singleton.mpr ⟨_,he⟩))

#print axioms principal
#print axioms determinant
end Koszul
end HigherReconstruction.D5Contact.Formal.Geometry.Height

