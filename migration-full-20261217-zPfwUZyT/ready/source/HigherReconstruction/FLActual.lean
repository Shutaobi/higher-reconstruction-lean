import HigherReconstruction.FLChart

/-!
# The actual localized principal hypersurface quotient as a denominator chart
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Height
open IsLocalRing FiniteQuotient FiniteQuotient.Recognition
open FiniteQuotient.Recognition.Periodic FiniteQuotient.Recognition.Periodic.Depth
open scoped Classical
universe u
variable {S R M : Type u} [CommRing S] [CommRing R] [AddCommGroup M] [Module S M]



namespace Prime
variable (p : Ideal S) [p.IsPrime] [IsLocalRing (loc p)] (f : S)

abbrev base := (loc p) ⧸ Ideal.span {into p f}

variable [IsLocalRing (base p f)]

def chart : Chart p (Ideal.span {f}) (base p f) where
  π := (Ideal.Quotient.mk _).comp (into p)
  num := by
    intro z
    obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨⟨a,t⟩,he⟩ := IsLocalizedModule.surj p.primeCompl (Algebra.linearMap S (loc p)) y
    have h : into p t * y = into p a := by rw [into,←Algebra.smul_def];exact he
    exact ⟨a,t,t.property,by rw [RingHom.comp_apply,RingHom.comp_apply,←map_mul,h]⟩
  fibre := by
    intro x
    rw [RingHom.comp_apply,←contracted p x]
    change into p x ∈ Ideal.comap (Ideal.Quotient.mk _) (maximalIdeal (base p f)) ↔ _
    rw [eq_maximalIdeal (Ideal.comap_isMaximal_of_surjective
      (Ideal.Quotient.mk (Ideal.span {into p f})) Ideal.Quotient.mk_surjective
      (K:=maximalIdeal (base p f)))]
  zero := by
    intro g
    rw [RingHom.comp_apply,Ideal.Quotient.eq_zero_iff_mem,←mem,Ideal.map_span,
      Set.image_singleton]

#print axioms chart
end Prime
end HigherReconstruction.D5Contact.Formal.Geometry.Height

