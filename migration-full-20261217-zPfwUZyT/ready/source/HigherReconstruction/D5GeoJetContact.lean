import HigherReconstruction.D5GeoJetCoordinates
import HigherReconstruction.D5OrdinaryContactFinal
/-! Two meanings of contact to order 22. The first permits arbitrary
automorphisms and units of the ordinary Artin algebra itself. The second
uses formally inverse substitutions and tests congruence only to order 22. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry
namespace Jets22
open V QuotientLift QuotientTangent QuotientContact
open MvPowerSeries (X C constantCoeff)
open Singular (polys subAt ordinary)
universe u
variable {K : Type u} [Field K]
local notation "m" => ordinary K
local notation "𝕏" => (X x : S K)
set_option maxRecDepth 8192
set_option maxHeartbeats 850000

variable [CharZero K] {c d : K}

abbrev Ambient (K : Type u) [Field K] := RingAt (ordinary K ^ 23)

def Contact (c d : K) : Prop :=
  ∃ (e : Ambient K ≃ₐ[K] Ambient K) (u : Ambient K),
    IsUnit u ∧ u * e (cut (m^23) (H_c c)) = cut (m^23) (H_c d)

/-- Detect the parameter on the orbit of the actual truncated equation. -/
theorem contact_iff : Contact c d ↔ c = d := by
  constructor
  · rintro ⟨e,u,hu,h⟩
    have sm : m^23 ≤ m^2 := Ideal.pow_le_pow_right (by decide)
    obtain ⟨a,b,ha,hb,ea,left,right⟩ := tangent sm sm 23 le_rfl le_rfl e
    obtain ⟨v,rfl⟩ := cut_onto _ u
    refine distinguish_of_tangent_inverse (unit_lift sm hu) a b ha hb left (right t) ?_
    rw [← cut_zero,map_sub,map_mul,ea,h,sub_self]
  · rintro rfl
    exact ⟨AlgEquiv.refl,1,isUnit_one,one_mul _⟩

def FormalContact (c d : K) : Prop :=
  ∃ (u : S K) (a b : V → S K) (ha : ∀ j, constantCoeff (a j) = 0)
      (hb : ∀ j, constantCoeff (b j) = 0),
    IsUnit u ∧ (∀ j, subAt b hb (subAt a ha (X j)) = X j) ∧
    (∀ j, subAt a ha (subAt b hb (X j)) = X j) ∧
    u * subAt a ha (H_c c) - H_c d ∈ m^23

theorem distinguish_formal (h : FormalContact c d) : c = d := by
  obtain ⟨u,a,b,ha,hb,hu,al,bl,er⟩ := h
  exact OrdinaryContactFinal.distinguish_ordinary_22 hu a b ha hb al bl er

end Jets22
end HigherReconstruction.D5Contact.Formal.Geometry
