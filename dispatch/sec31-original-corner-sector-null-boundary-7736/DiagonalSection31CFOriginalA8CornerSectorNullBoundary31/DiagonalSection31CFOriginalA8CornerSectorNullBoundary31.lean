import HigherReconstruction.DiagonalSection31CFOriginalA8CornerSectorShrink31
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Remove exactly the genuine coordinate corner boundary from the
original top-dimensional signed integral. The ambient measure is the
finite product of real Lebesgue measures on the original A.8 slots.
This is not a codimension-one Stokes statement. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
open MeasureTheory

variable {b n : ℕ}

theorem cf31A8CornerSector_boundaryNull31 (C : Finset (Slot b n)) :
    actualRealSlotVolume31 b n (cf31A8CornerSector C \ cf31A8CornerStrict C) = 0 := by
  have hz : ∀ᵐ x ∂(actualRealSlotVolume31 b n), ∀ i : Slot b n, x i ≠ (0 : ℝ) := by
    change ∀ᵐ x ∂(MeasureTheory.Measure.pi (fun _ : Slot b n =>
      (volume : MeasureTheory.Measure ℝ))), ∀ i : Slot b n, x i ≠ (0 : ℝ)
    exact ae_all_iff.2 fun i => MeasureTheory.Measure.ae_eval_ne
      (fun _ : Slot b n => (volume : MeasureTheory.Measure ℝ)) i (0 : ℝ)
  refine measure_eq_zero_iff_ae_notMem.2 (hz.mono fun x hx h => ?_)
  have hpos : x ∈ cf31A8CornerStrict C := fun k hk =>
    lt_of_le_of_ne (h.1 k hk) (Ne.symm (hx k))
  exact h.2 hpos

theorem cf31A8CornerSector_restrict_interior31
    (C : Finset (Slot b n)) (s : Set (Chart ℝ b n)) :
    (actualRealSlotVolume31 b n).restrict (s ∩ cf31A8CornerSector C) =
      (actualRealSlotVolume31 b n).restrict (s ∩ cf31A8CornerStrict C) := by
  apply MeasureTheory.Measure.restrict_congr_set
  have h := measure_eq_zero_iff_ae_notMem.1 (cf31A8CornerSector_boundaryNull31 C)
  refine h.mono fun x hx => ?_
  change (x ∈ s ∩ cf31A8CornerSector C) = (x ∈ s ∩ cf31A8CornerStrict C)
  apply propext
  refine ⟨fun hS => ⟨hS.1, ?_⟩, fun hT => ⟨hT.1, cf31A8CornerStrict_subset_sector C hT.2⟩⟩
  by_contra hn
  exact hx ⟨hS.2, hn⟩

theorem cf31A8CornerSector_signedIntegral_interior31
    (C : Finset (Slot b n)) (s : Set (Chart ℝ b n)) (a : Chart ℝ b n → ℝ) :
    (∫ y in s ∩ cf31A8CornerSector C, a y ∂(actualRealSlotVolume31 b n)) =
      ∫ y in s ∩ cf31A8CornerStrict C, a y ∂(actualRealSlotVolume31 b n) := by
  rw [cf31A8CornerSector_restrict_interior31 C s]

end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end

#print axioms HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.cf31A8CornerSector_boundaryNull31
#print axioms HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.cf31A8CornerSector_restrict_interior31
#print axioms HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.cf31A8CornerSector_signedIntegral_interior31
