import D5GeoKMOriginalValuationPair
import Mathlib.Tactic.FieldSimp

/-! The explicit ratio-or-inverse premise used by the original five
coordinates follows from comparability of divisibility in the test
ring and the usual fractional representation in F.  This is the
ring-level input from a standard valuation-ring test, separate from
the Scheme valuative criterion. -/
noncomputable section
namespace HigherReconstruction.D5Contact.HROriginalValuationPair
universe u v
variable {V : Type u} {F : Type v} [CommRing V] [Field F]

theorem valuation_comparison_from_fraction_span (ι : V →+* F)
    (compare : ∀ a b : V, a ∣ b ∨ b ∣ a)
    (fraction : ∀ x : F, ∃ a b : V, ι b ≠ 0 ∧ x = ι a / ι b)
    (x : F) (hx : x ≠ 0) :
    (∃ r : V, ι r = x) ∨ ∃ r : V, ι r = x⁻¹ := by
  obtain ⟨a, b, hb, hread⟩ := fraction x
  have ha : ι a ≠ 0 := by
    intro hzero
    apply hx
    rw [hread, hzero, zero_div]
  rcases compare a b with ⟨r, hr⟩ | ⟨r, hr⟩
  · right
    refine ⟨r, ?_⟩
    have hbr : ι b = ι a * ι r := by rw [hr, map_mul]
    rw [hread, inv_div, hbr, mul_comm (ι a) (ι r)]
    field_simp [ha]
  · left
    refine ⟨r, ?_⟩
    have har : ι a = ι b * ι r := by rw [hr, map_mul]
    rw [hread, har, mul_comm (ι b) (ι r)]
    field_simp [hb]

#print axioms valuation_comparison_from_fraction_span
end HigherReconstruction.D5Contact.HROriginalValuationPair
