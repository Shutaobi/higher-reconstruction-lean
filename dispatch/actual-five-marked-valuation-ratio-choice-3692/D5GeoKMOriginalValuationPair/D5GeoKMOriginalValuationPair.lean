import Mathlib.Algebra.Field.Basic

/-! The point-level valuation normalization for a projective pair.
The sole valuation hypothesis is the explicit ratio-or-inverse property
of the chosen inclusion in its fraction field. No scheme properness or
extension of a closed image is asserted by this theorem. -/
noncomputable section
namespace HigherReconstruction.D5Contact.HROriginalValuationPair

universe u v w
variable {R : Type u} {F : Type v} [CommRing R] [Field F]

def pairChartRead (ι : R →+* F) (x y : F) (first : Bool) (r : R) : Prop :=
  if first then y ≠ 0 ∧ ι r = x / y else x ≠ 0 ∧ ι r = y / x

theorem pairChartRead_exists (ι : R →+* F)
    (valuation : ∀ a : F, a ≠ 0 → (∃ r : R, ι r = a) ∨ (∃ r : R, ι r = a⁻¹))
    (x y : F) (h : x ≠ 0 ∨ y ≠ 0) :
    ∃ first : Bool, ∃ r : R, pairChartRead ι x y first r := by
  by_cases hy : y = 0
  · have hx : x ≠ 0 := h.resolve_right (fun z => z hy)
    refine ⟨false, 0, ?_⟩
    exact ⟨hx, by rw [map_zero, hy, zero_div]⟩
  · by_cases hx : x = 0
    · refine ⟨true, 0, ?_⟩
      exact ⟨hy, by rw [map_zero, hx, zero_div]⟩
    · rcases valuation (x / y) (div_ne_zero hx hy) with ⟨r, hr⟩ | ⟨r, hr⟩
      · exact ⟨true, r, hy, hr⟩
      · exact ⟨false, r, hx, hr.trans (inv_div x y)⟩

theorem coordinateFamily_exists {J : Type w} (ι : R →+* F)
    (valuation : ∀ a : F, a ≠ 0 → (∃ r : R, ι r = a) ∨ (∃ r : R, ι r = a⁻¹))
    (x y : J → F) (h : ∀ j, x j ≠ 0 ∨ y j ≠ 0) :
    ∃ first : J → Bool, ∃ r : J → R, ∀ j, pairChartRead ι (x j) (y j) (first j) (r j) := by
  let b : J → Bool := fun j => Classical.choose (pairChartRead_exists ι valuation (x j) (y j) (h j))
  let r : J → R := fun j => Classical.choose
    (Classical.choose_spec (pairChartRead_exists ι valuation (x j) (y j) (h j)))
  exact ⟨b, r, fun j => Classical.choose_spec
    (Classical.choose_spec (pairChartRead_exists ι valuation (x j) (y j) (h j)))⟩

#print axioms pairChartRead_exists
#print axioms coordinateFamily_exists
end HigherReconstruction.D5Contact.HROriginalValuationPair
