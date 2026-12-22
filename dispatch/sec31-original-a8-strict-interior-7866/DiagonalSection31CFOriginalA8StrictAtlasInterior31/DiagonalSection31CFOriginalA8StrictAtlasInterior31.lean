import HigherReconstruction.DiagonalSection31CFOriginalA8CornerSectorShrink31
import HigherReconstruction.DiagonalSection31CFOriginalA8LabelledForgetPhaseGerm31
import HigherReconstruction.HRMarkedCFOriginalAffineOrbitHomeomorphism31
import Mathlib.Topology.Homeomorph.Lemmas

/-! The interior of the given compactification is read in the exact
first-aerial slice, without a new compactification or a new orbit.
The strict locus is characterized locally in the given corner atlas.
Its open embedding, native inverse and compatibility are conclusions
from that and the original topological embedding. No smooth structure,
orientation equality or integral is inferred from a homeomorphism. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

variable {b n : ℕ}

def cf31OriginalA8StrictAtlasLocus
    {X ι : Type*} [TopologicalSpace X] (V : ι → Set X)
    (C : ι → Finset (Slot b n)) (W : (i : ι) → Set (cf31A8CornerSector (C i)))
    (c : (i : ι) → V i ≃ₜ W i) : Set X :=
  ⋃ i, (Subtype.val : V i → X) ''
    {z : V i | (c i z).val.val ∈ cf31A8CornerStrict (C i)}

theorem cf31OriginalA8_strictAtlasLocus_open_range31
    {X ι : Type*} [TopologicalSpace X] (j : cf31OriginalOpenOrbit b n → X)
    (V : ι → Set X) (C : ι → Finset (Slot b n))
    (W : (i : ι) → Set (cf31A8CornerSector (C i)))
    (c : (i : ι) → V i ≃ₜ W i)
    (hV : ∀ i, IsOpen (V i)) (hc : (⋃ i, V i) = Set.univ)
    (hi : ∀ i (z : V i), (c i z).val.val ∈ cf31A8CornerStrict (C i) ↔ z.val ∈ Set.range j) :
    IsOpen (cf31OriginalA8StrictAtlasLocus V C W c) ∧
      cf31OriginalA8StrictAtlasLocus V C W c = Set.range j := by
  let T (i : ι) : Set (V i) := {z | (c i z).val.val ∈ cf31A8CornerStrict (C i)}
  have hT (i : ι) : IsOpen (T i) :=
    (cf31A8CornerStrict_open (C i)).preimage
      (continuous_subtype_val.comp (continuous_subtype_val.comp (c i).continuous))
  constructor
  · exact isOpen_iUnion fun i => (hT i).trans (hV i)
  · ext x
    constructor
    · intro hx
      change x ∈ ⋃ i, (Subtype.val : V i → X) '' T i at hx
      obtain ⟨i, z, hz, rfl⟩ := Set.mem_iUnion.1 hx
      exact (hi i z).1 hz
    · intro hx
      have hxV : x ∈ ⋃ i, V i := by
        rw [hc]
        exact Set.mem_univ x
      obtain ⟨i, hiV⟩ := Set.mem_iUnion.1 hxV
      let z : V i := ⟨x, hiV⟩
      have hz : z ∈ T i := (hi i z).2 hx
      change x ∈ ⋃ i, (Subtype.val : V i → X) '' T i
      exact Set.mem_iUnion.2 ⟨i, z, hz, rfl⟩

theorem cf31OriginalA8_nativeSliceToStrictInterior31
    {X ι : Type*} [TopologicalSpace X] (j : cf31OriginalOpenOrbit b n → X)
    (V : ι → Set X) (C : ι → Finset (Slot b n))
    (W : (i : ι) → Set (cf31A8CornerSector (C i)))
    (c : (i : ι) → V i ≃ₜ W i)
    (hj : Topology.IsEmbedding j)
    (hV : ∀ i, IsOpen (V i)) (hc : (⋃ i, V i) = Set.univ)
    (hi : ∀ i (z : V i), (c i z).val.val ∈ cf31A8CornerStrict (C i) ↔ z.val ∈ Set.range j) :
    IsOpen (cf31OriginalA8StrictAtlasLocus V C W c) ∧
      (∃ H : OpenChart ℝ b n ≃ₜ cf31OriginalA8StrictAtlasLocus V C W c,
        ∀ x, (H x).val =
          j ((cfOriginalConfAffineOrbitEquiv31 (K := ℝ) (b := b) (m := n)).symm x)) := by
  obtain ⟨ho, hr⟩ := cf31OriginalA8_strictAtlasLocus_open_range31 j V C W c hV hc hi
  let χ := cfOriginalConfAffineOrbitHomeomorph31 (K := ℝ) (b := b) (m := n)
  let H : OpenChart ℝ b n ≃ₜ cf31OriginalA8StrictAtlasLocus V C W c :=
    χ.symm.trans (hj.toHomeomorph.trans (Homeomorph.setCongr hr.symm))
  exact ⟨ho, H, fun _ => rfl⟩

end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end

#print axioms HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.cf31OriginalA8_strictAtlasLocus_open_range31
#print axioms HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.cf31OriginalA8_nativeSliceToStrictInterior31
