import HigherReconstruction.D5GeoFixedInjective
import HigherReconstruction.D5GeoFixedSurjective

noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Fibre.McKay.FixedEquivalence
open Chart (Ring3)
open CovariantChart (onCentral onFixed fixedPair)
universe u
variable {K : Type u} [Field K] [CharZero K]

def centralEquiv (ι : K) (hi : ι^2 = -1) (α β : K)
    (ha : α^2-α+1=0) (hb : β=α⁻¹)
    (ab : α*β=1) (hα : α^3 = -1) (hβ : β^3 = -1) :
    Fibre.RingOf (Surface.surf : Ring3 K) ≃ₐ[K] fixedPair α β :=
  AlgEquiv.ofBijective (onFixed ι hi α β ab hα hβ) ⟨by
    intro x y h
    apply FixedInjective.onCentral_injective ι hi
    exact congrArg Subtype.val h,
    FixedSurjective.onFixed_surjective ι hi α β ha hb ab hα hβ⟩

theorem centralEquiv_apply (ι : K) (hi : ι^2 = -1) (α β : K)
    (ha : α^2-α+1=0) (hb : β=α⁻¹)
    (ab : α*β=1) (hα : α^3 = -1) (hβ : β^3 = -1)
    (f : Fibre.RingOf (Surface.surf : Ring3 K)) :
    centralEquiv ι hi α β ha hb ab hα hβ f = onFixed ι hi α β ab hα hβ f :=
  rfl

#print axioms centralEquiv
#print axioms centralEquiv_apply
end HigherReconstruction.D5Contact.Formal.Geometry.Fibre.McKay.FixedEquivalence
end
