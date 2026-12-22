import HigherReconstruction.FMSocle

/-!
# A three-variable Koszul identity rules out a socle after two cuts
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

theorem exchange (hf : f ≠ 0) {u v w r s t : S}
    (h₁ : x*v-y*u = f*r) (h₂ : x*w-z*u = f*s) (h₃ : y*w-z*v = f*t) :
    z*r = x*(-t)+y*s := by
  apply mul_left_cancel₀ hf
  calc
    f*(z*r) = z*(f*r) := mul_left_comm ..
    _ = x*(-(f*t))+y*(f*s) := by rw [←h₁,←h₂,←h₃];ring
    _ = f*(x*(-t)+y*s) := by ring

theorem two_cuts (hx : x ≠ 0) (hy : NZ (Ideal.span {x}) y)
    (hz : NZ (addOne (Ideal.span {x}) y) z)
    (hf : f ≠ 0) (ha : NZ (Ideal.span {f}) a) {g : S}
    (h₁ : x*g ∈ addOne (Ideal.span {f}) a)
    (h₂ : y*g ∈ addOne (Ideal.span {f}) a)
    (h₃ : z*g ∈ addOne (Ideal.span {f}) a) :
    g ∈ addOne (Ideal.span {f}) a := by
  obtain ⟨i,u,ei⟩ := pair_mem.mp h₁
  obtain ⟨j,v,ej⟩ := pair_mem.mp h₂
  obtain ⟨k,w,ek⟩ := pair_mem.mp h₃
  obtain ⟨r,er⟩ := determinant ha ei ej
  obtain ⟨s,es⟩ := determinant ha ei ek
  obtain ⟨t,et⟩ := determinant ha ej ek
  obtain ⟨b,c,eb⟩ := pair_mem.mp (hz _ (pair_mem.mpr ⟨_,_,exchange hf er es et⟩))
  have rel : y*(u+f*c) = x*(v-f*b) := by
    rw [eb] at er
    calc
      _ = y*u + f*(x*b+y*c) - f*(x*b) := by ring
      _ = x*(v-f*b) := by rw [←er];ring
  obtain ⟨d,du,dv⟩ := partial_relation hx hy rel
  have ex : x*(g-a*d) ∈ Ideal.span {f} := Ideal.mem_span_singleton.mpr
    ⟨i-a*c,by rw [mul_sub,mul_left_comm x a,ei,←du];ring⟩
  have ey : y*(g-a*d) ∈ Ideal.span {f} := Ideal.mem_span_singleton.mpr
    ⟨j+a*b,by rw [mul_sub,mul_left_comm y a,ej,←dv];ring⟩
  exact (add_one_mem _ _ _).mpr ⟨d,principal hx hy hf ex ey⟩

#print axioms exchange
#print axioms two_cuts
end Koszul
end HigherReconstruction.D5Contact.Formal.Geometry.Height

