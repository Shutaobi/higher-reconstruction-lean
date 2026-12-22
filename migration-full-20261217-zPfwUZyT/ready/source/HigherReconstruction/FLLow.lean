import HigherReconstruction.FLChart
import HigherReconstruction.FLFlags

/-!
# Lifting a principal maximal ideal through the literal denominator chart
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Height
open IsLocalRing FiniteQuotient FiniteQuotient.Recognition
open FiniteQuotient.Recognition.Periodic FiniteQuotient.Recognition.Periodic.Depth
open scoped Classical
universe u
variable {S R M : Type u} [CommRing S] [CommRing R] [AddCommGroup M] [Module S M]



namespace Chart
variable [IsLocalRing R] {p I : Ideal S} [p.IsPrime] (c : Chart p I R)

theorem extra (a g : S) :
    c.π g ∈ Ideal.span {c.π a} ↔ At p (addOne I a) g := by
  rw [Ideal.mem_span_singleton]
  constructor
  · rintro ⟨z,he⟩
    obtain ⟨r,s,hs,hr⟩ := c.num z
    have h : c.π (s*g-a*r) = 0 := by
      rw [map_sub,map_mul,map_mul,he,mul_left_comm,hr,sub_self]
    obtain ⟨t,ht,ht'⟩ := (c.zero _).mp h
    refine ⟨t*s,(inferInstance : p.IsPrime).mul_notMem ht hs,(add_one_mem _ _ _).mpr ⟨t*r,?_⟩⟩
    rw [mul_sub,mul_left_comm t a,←mul_assoc] at ht'
    exact ht'
  · rintro ⟨s,hs,hm⟩
    obtain ⟨r,hr⟩ := (add_one_mem _ _ _).mp hm
    have e : c.π (s*g-a*r) = 0 :=
      (c.zero _).mpr ⟨1,(inferInstance : p.IsPrime).one_notMem,by rw [one_mul];exact hr⟩
    rw [map_sub,map_mul,map_mul,sub_eq_zero] at e
    obtain ⟨u,hu⟩ := (c.unit hs).exists_left_inv
    exact ⟨u*c.π r,by rw [mul_left_comm,←e,←mul_assoc,hu,one_mul]⟩

include c in
theorem transfer (lo : ¬Two I p) (l : List R) (g : ideal l = maximalIdeal R) (r : Weak R l) :
    LowRegular I p := by
  obtain ⟨h₀,x,hx,h₁⟩ := Prime.low_generators l g r (mt c.two_at lo)
  constructor
  · intro hn u hu
    rw [←c.zero]
    exact (Submodule.mem_bot _).mp (h₀ (mt c.one_at hn) ▸ (c.fibre u).mpr hu)
  · intro _
    obtain ⟨a,s,hs,he⟩ := c.num x
    refine ⟨a,(c.fibre a).mp (he ▸ (maximalIdeal R).mul_mem_left _ hx),fun u hu => ?_⟩
    rw [←c.extra,Ideal.mem_span_singleton]
    obtain ⟨z,hz⟩ := Ideal.mem_span_singleton.mp (h₁ ((c.fibre u).mpr hu))
    obtain ⟨t,ht⟩ := (c.unit hs).exists_left_inv
    exact ⟨t*z,by rw [←he,hz,←mul_assoc,mul_comm (c.π s) x,mul_assoc x,
      mul_comm (c.π s) t,ht,mul_one]⟩

#print axioms extra
#print axioms transfer
end Chart
end HigherReconstruction.D5Contact.Formal.Geometry.Height

