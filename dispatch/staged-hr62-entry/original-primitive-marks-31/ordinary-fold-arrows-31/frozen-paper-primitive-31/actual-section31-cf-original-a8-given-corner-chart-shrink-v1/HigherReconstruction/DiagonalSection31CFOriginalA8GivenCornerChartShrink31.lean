import HigherReconstruction.DiagonalSection31CFOriginalA8CornerSectorShrink31
import Mathlib.Topology.Constructions

/-! The published chart is used in its given local model, not replaced
by another compactification. Shrink one chart on the compact carrier
before intersecting with the original interior. The resulting open
neighborhood still contains its original center even at a corner. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

variable {b n : ℕ}

theorem cf31OriginalA8_shrinkGivenCornerChart31
    {X : Type*} [TopologicalSpace X] (V : Set X) (hV : IsOpen V)
    (C : Finset (Slot b n)) (W : Set (cf31A8CornerSector C)) (hW : IsOpen W)
    (c : V ≃ₜ W) (x : V) :
    ∃ (V' : Set X) (U K : Set (Chart ℝ b n)),
      IsOpen V' ∧ x.val ∈ V' ∧ V' ⊆ V ∧
      IsOpen U ∧ IsCompact K ∧ U ⊆ K ∧
      K ⊆ (Subtype.val : cf31A8CornerSector C → Chart ℝ b n) '' W ∧
      ∀ z : V, ((c z).val).val ∈ U ↔
        (z.val ∈ V' ∧ (((c z).val).val) ∈ cf31A8CornerStrict C) := by
  let S : Set (Chart ℝ b n) := cf31A8CornerSector C
  let p : S → Chart ℝ b n := Subtype.val
  obtain ⟨B, K, hBo, hxB, hK, hBK, hKW, hAo⟩ :=
    cf31A8CornerChart_shrink31 C W (c x).val hW (c x).property
  let T : Set V := {z | (c z).val ∈ B}
  let V' : Set X := (Subtype.val : V → X) '' T
  let U : Set (Chart ℝ b n) := (p '' B) ∩ cf31A8CornerStrict C
  have hT : IsOpen T := hBo.preimage (continuous_subtype_val.comp c.continuous)
  have hV' : IsOpen V' := hT.trans hV
  have hmemV (z : V) : z.val ∈ V' ↔ (c z).val ∈ B := by
    constructor
    · rintro ⟨z', hz', e⟩
      have ez : z' = z := Subtype.ext e
      rw [← ez]
      exact hz'
    · intro hz
      exact ⟨z, hz, rfl⟩
  have hmemU (z : V) : ((c z).val).val ∈ U ↔
      ((c z).val ∈ B ∧ ((c z).val).val ∈ cf31A8CornerStrict C) := by
    constructor
    · rintro ⟨⟨u, hu, huEq⟩, hs⟩
      have hEq : u = (c z).val := Subtype.ext huEq
      exact ⟨hEq ▸ hu, hs⟩
    · rintro ⟨hz, hs⟩
      exact ⟨⟨(c z).val, hz, rfl⟩, hs⟩
  refine ⟨V', U, K, hV', (hmemV x).2 hxB, ?_, hAo, hK, ?_, hKW, ?_⟩
  · rintro z ⟨u, _, rfl⟩
    exact u.property
  · exact fun _ h => hBK h.1
  · intro z
    exact (hmemU z).trans (and_congr (hmemV z).symm Iff.rfl)

end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end

#print axioms HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.cf31OriginalA8_shrinkGivenCornerChart31
