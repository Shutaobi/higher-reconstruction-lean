import HigherReconstruction.D5GeoJetCoordinates
/-! An isomorphism of the two ordinary truncated hypersurface rings
already forces equality of c. The multiplier is shown invertible
from the quadratic part; an identification of relation generators
or lift to completed rings is not required. -/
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

def relation (c : K) : Ideal (S K) := equationIdeal (H_c c) ⊔ m^23
abbrev Fibre (c : K) := RingAt (relation c)

theorem small (c : K) : relation c ≤ m^2 := by
  rw [relation,sup_le_iff,equationIdeal,Ideal.span_singleton_le_iff_mem]
  exact ⟨H_c_in_m2 c,Ideal.pow_le_pow_right (by decide)⟩

/-- Nonzero order two in the target tangent coordinates prevents
a nonunit coefficient of the target equation modulo any error of
order at least three (here, order 23). -/
theorem coefficient_unit {a b : V → S K}
    {ha : ∀ j, constantCoeff (a j) = 0} {hb : ∀ j, constantCoeff (b j) = 0}
    (left : ∀ j, subAt b hb (subAt a ha (X j)) - X j ∈ m^2)
    {v : S K} (err : subAt a ha (H_c c) - v * H_c d ∈ m^23) : IsUnit v := by
  apply MvPowerSeries.isUnit_iff_constantCoeff.mpr
  apply isUnit_iff_ne_zero.mpr
  intro hz
  have hv1 := OrdinaryProjection.constant_ordinary hz
  have hv : v * H_c d ∈ m^3 := OrdinaryContactJets.mul_levels
    (OrdinaryContactJets.mem_one hv1) (H_c_in_m2 d)
  have hv' : subAt a ha (H_c c) ∈ m^3 := by
    simpa only [sub_add_cancel] using Ideal.add_mem _ (Ideal.pow_le_pow_right
      (I:=m) (by decide : 3≤23) err) hv
  have hs := OrdinaryProjection.subAt_preserves a ha 3 (H_c_mod_three c)
  rw [map_sub,map_pow] at hs
  have hm : (subAt a ha 𝕏)^2 ∈ m^3 := by
    simpa only [sub_sub_cancel] using Ideal.sub_mem _ hv' hs
  have ht := OrdinaryFamilyJet.order_ordinary hm
  rw [pow_two,MvPowerSeries.order_mul,image_order_one left] at ht
  norm_num at ht

/-- Canonical equations need not be marked on either truncated ring. -/
theorem distinguish_fibres (e : Fibre c ≃ₐ[K] Fibre d) : c = d := by
  obtain ⟨a,b,ha,hb,ea,left,right⟩ :=
    tangent (small c) (small d) 23 le_sup_right le_sup_right e
  have h0 : cut (relation c) (H_c c) = 0 :=
    cut_zero.mpr ((show equationIdeal (H_c c) ≤ relation c from le_sup_left)
      (Ideal.mem_span_singleton_self _))
  have h1 : subAt a ha (H_c c) ∈ relation d := by
    rw [← cut_zero,ea,h0,map_zero]
  obtain ⟨p,hp,y,hy,eq⟩ := Submodule.mem_sup.mp h1
  obtain ⟨v,rfl⟩ := Ideal.mem_span_singleton'.mp hp
  have err : subAt a ha (H_c c) - v * H_c d ∈ m^23 := by
    rw [← eq,add_sub_cancel_left]
    exact hy
  obtain ⟨u,rfl⟩ := coefficient_unit left err
  refine distinguish_of_tangent_inverse (u⁻¹).isUnit a b ha hb left (right t) ?_
  have hm := Ideal.mul_mem_left _ (↑u⁻¹ : S K) err
  rw [mul_sub,← mul_assoc,Units.inv_mul,one_mul] at hm
  exact hm

theorem fibre_iff : Nonempty (Fibre c ≃ₐ[K] Fibre d) ↔ c = d := by
  constructor
  · rintro ⟨e⟩; exact distinguish_fibres e
  · rintro rfl; exact ⟨AlgEquiv.refl⟩

end Jets22
end HigherReconstruction.D5Contact.Formal.Geometry
