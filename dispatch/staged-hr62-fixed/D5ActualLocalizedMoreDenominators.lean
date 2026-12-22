import HigherReconstruction.GGStalk

/-! A statement about the actual localized linear map is stable under
inverting more denominators. No finite presentation of the source or
target is introduced here. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer
universe u
variable {R M N : Type u} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

theorem actualLocalized_bijective_of_more_denominators
    {S Q : Submonoid R} (f : M →ₗ[R] N) (hSQ : S ≤ Q)
    (h : Function.Bijective (Zariski.localized (X := M) (Y := N) S f)) :
    Function.Bijective (Zariski.localized (X := M) (Y := N) Q f) := by
  constructor
  · apply (Zariski.test_inj Q f).mpr
    intro x hx
    obtain ⟨s, hs⟩ := (Zariski.test_inj S f).mp h.1 x hx
    exact ⟨⟨s.val, hSQ s.property⟩, hs⟩
  · apply (Zariski.test_surj Q f).mpr
    intro y
    obtain ⟨s, x, hs⟩ := (Zariski.test_surj S f).mp h.2 y
    exact ⟨⟨s.val, hSQ s.property⟩, x, hs⟩

#print axioms actualLocalized_bijective_of_more_denominators
end HigherReconstruction.D5ActualAffine
end
