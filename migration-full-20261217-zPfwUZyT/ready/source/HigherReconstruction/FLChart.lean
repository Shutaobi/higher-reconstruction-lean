import HigherReconstruction.FLMap

/-!
# Contracting prime flags from the local quotient to the given ambient prime
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Height
open IsLocalRing FiniteQuotient FiniteQuotient.Recognition
open FiniteQuotient.Recognition.Periodic FiniteQuotient.Recognition.Periodic.Depth
open scoped Classical
universe u
variable {S R M : Type u} [CommRing S] [CommRing R] [AddCommGroup M] [Module S M]



/-- A cleared-denominator description of a local quotient, with the
    actual localization ideal detected on elements. -/
structure Chart (p I : Ideal S) (R : Type u) [CommRing R] [IsLocalRing R] where
  π : S →+* R
  num : ∀ z : R, ∃ a s : S, s ∉ p ∧ π s * z = π a
  fibre : ∀ g : S, π g ∈ maximalIdeal R ↔ g ∈ p
  zero : ∀ g : S, π g = 0 ↔ At p I g

namespace Chart
variable [IsLocalRing R] {p I : Ideal S} (c : Chart p I R)

theorem unit {s : S} (hs : s ∉ p) : IsUnit (c.π s) := by
  by_contra hu
  exact hs ((c.fibre s).mp hu)

theorem reflect {J K : Ideal R} (h : J.comap c.π ≤ K.comap c.π) : J ≤ K := by
  intro z hz
  obtain ⟨a,s,hs,he⟩ := c.num z
  obtain ⟨r,hr⟩ := (c.unit hs).exists_left_inv
  have ha : c.π a ∈ K := h (show a ∈ J.comap c.π from
    (show c.π a ∈ J from he ▸ J.mul_mem_left _ hz))
  have hx := K.mul_mem_left r ha
  rwa [←he,←mul_assoc,hr,one_mul] at hx

theorem strict {J K : Ideal R} (h : J < K) : J.comap c.π < K.comap c.π :=
  lt_of_le_not_ge (Ideal.comap_mono h.le) (fun u => h.not_ge (c.reflect u))

theorem ground (J : Ideal R) : I ≤ J.comap c.π := by
  intro z hz
  have e := (c.zero z).mpr ⟨1,fun h => by
    have hf := (c.fibre 1).mpr h
    rw [map_one] at hf
    exact hf isUnit_one,by rw [one_mul];exact hz⟩
  change c.π z ∈ J
  rw [e]
  exact J.zero_mem

theorem max_eq : (maximalIdeal R).comap c.π = p := Ideal.ext c.fibre

theorem one {J : Ideal R} (h : One ⊥ J) : One I (J.comap c.π) := by
  obtain ⟨K,hK,_,hl⟩ := h
  exact ⟨_,hK.comap c.π,c.ground _,c.strict hl⟩

include c in
theorem one_at (h : One ⊥ (maximalIdeal R)) : One I p :=
  c.max_eq ▸ c.one h

include c in
theorem two_at (h : Two ⊥ (maximalIdeal R)) : Two I p := by
  obtain ⟨K,hK,hl,ho⟩ := h
  exact ⟨_,hK.comap c.π,(c.strict hl).trans_le c.max_eq.le,c.one ho⟩

#print axioms one_at
#print axioms two_at
end Chart
end HigherReconstruction.D5Contact.Formal.Geometry.Height

