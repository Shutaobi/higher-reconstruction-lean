import Mathlib.Algebra.Module.LocalizedModule.Basic
import Mathlib.RingTheory.Localization.AtPrime.Basic

/-! # The original End is already localized at the closed point

For the same pre-deletion Γ = End_R(R × M) over local R, each
denominator outside the maximal ideal acts invertibly. Thus the
identity is the actual localization map on Γ. This is the closed
prime of the usual H1 condition, not a global-dimension assertion. -/

namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Four

open IsLocalRing
universe u
variable {R M : Type u} [CommRing R] [IsLocalRing R] [AddCommGroup M] [Module R M]
local notation "Γ" => Module.End R (R × M)

theorem originalEndMaximalIdentityIsLocalized :
    IsLocalizedModule (maximalIdeal R).primeCompl (LinearMap.id : Γ →ₗ[R] Γ) where
  map_units s := by
    have h : (s : R) ∉ maximalIdeal R := s.property
    have hu : IsUnit (s : R) := by
      simpa only [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, Classical.not_not] using h
    exact hu.map (algebraMap R (Module.End R Γ))
  surj g := ⟨(g, 1), one_smul _ _⟩
  exists_of_eq h := ⟨1, congrArg _ h⟩

#print axioms originalEndMaximalIdentityIsLocalized
end HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Four
