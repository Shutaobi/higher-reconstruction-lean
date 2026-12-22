import HigherReconstruction.DiagonalSection31ActualRealChartDomain31
import Mathlib.Topology.Compactness.LocallyCompact
import Mathlib.Topology.Order.OrderClosed

/-! Shrink a genuine corner-coordinate domain on the same real A.8
slot chart. The closed model permits zero on exactly the designated
corner coordinates. Its strict part is ambient open; compactness is
taken in the closed model, not presumed on its strict part. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

variable {b n : ℕ}

def cf31A8CornerSector (C : Finset (Slot b n)) : Set (Chart ℝ b n) :=
  {v | ∀ k ∈ C, (0 : ℝ) ≤ v k}

def cf31A8CornerStrict (C : Finset (Slot b n)) : Set (Chart ℝ b n) :=
  {v | ∀ k ∈ C, (0 : ℝ) < v k}

theorem cf31A8CornerSector_closed (C : Finset (Slot b n)) :
    IsClosed (cf31A8CornerSector C) := by
  have e : cf31A8CornerSector C =
      ⋂ i : (↥C), (fun y : Chart ℝ b n => y i.val) ⁻¹' Set.Ici (0 : ℝ) := by
    ext y
    simp only [cf31A8CornerSector, Set.mem_setOf_eq, Set.mem_iInter, Set.mem_preimage,
      Set.mem_Ici, Subtype.forall, Finset.mem_coe]
  rw [e]
  exact isClosed_iInter fun i => isClosed_Ici.preimage (continuous_apply i.val)

theorem cf31A8CornerStrict_open (C : Finset (Slot b n)) :
    IsOpen (cf31A8CornerStrict C) := by
  have e : cf31A8CornerStrict C =
      ⋂ i : (↥C), (fun y : Chart ℝ b n => y i.val) ⁻¹' Set.Ioi (0 : ℝ) := by
    ext y
    simp only [cf31A8CornerStrict, Set.mem_setOf_eq, Set.mem_iInter, Set.mem_preimage,
      Set.mem_Ioi, Subtype.forall, Finset.mem_coe]
  rw [e]
  exact isOpen_iInter_of_finite fun i => isOpen_Ioi.preimage (continuous_apply i.val)

theorem cf31A8CornerStrict_subset_sector (C : Finset (Slot b n)) :
    cf31A8CornerStrict C ⊆ cf31A8CornerSector C :=
  fun _ hv i hi => (hv i hi).le

/-- Shrink W at a genuine corner point. Krel is compact for the
relative topology, and K is its compact image in the original slot
coordinates. The intersection of the new relative-open neighborhood
with the strict sector is the ambient-open interior chart domain. -/
theorem cf31A8CornerChart_shrink31 (C : Finset (Slot b n))
    (W : Set (cf31A8CornerSector C)) (v : cf31A8CornerSector C)
    (hW : IsOpen W) (hv : v ∈ W) :
    ∃ (V : Set (cf31A8CornerSector C)) (K : Set (Chart ℝ b n)),
      IsOpen V ∧ v ∈ V ∧ IsCompact K ∧
      (Subtype.val : cf31A8CornerSector C → Chart ℝ b n) '' V ⊆ K ∧
      K ⊆ (Subtype.val : cf31A8CornerSector C → Chart ℝ b n) '' W ∧
      IsOpen (((Subtype.val : cf31A8CornerSector C → Chart ℝ b n) '' V) ∩
        cf31A8CornerStrict C) := by
  let S : Set (Chart ℝ b n) := cf31A8CornerSector C
  let p : S → Chart ℝ b n := Subtype.val
  have hS : IsClosed S := cf31A8CornerSector_closed C
  letI : LocallyCompactSpace S := hS.locallyCompactSpace
  obtain ⟨Krel, hK, hvK, hKW⟩ := exists_compact_subset hW hv
  let V : Set S := interior Krel
  have hVo : IsOpen V := isOpen_interior
  have hVopen : ∃ O : Set (Chart ℝ b n), IsOpen O ∧ p ⁻¹' O = V :=
    isOpen_induced_iff.mp hVo
  obtain ⟨O, hO, hOV⟩ := hVopen
  have hs : cf31A8CornerStrict C ⊆ S := cf31A8CornerStrict_subset_sector C
  have he : (p '' V) ∩ cf31A8CornerStrict C = O ∩ cf31A8CornerStrict C := by
    ext y
    constructor
    · rintro ⟨⟨z, hz, rfl⟩, hy⟩
      exact ⟨show z ∈ p ⁻¹' O from hOV.symm ▸ hz, hy⟩
    · rintro ⟨ho, hy⟩
      let z : S := ⟨y, hs hy⟩
      have hz : z ∈ p ⁻¹' O := ho
      exact ⟨⟨z, hOV ▸ hz, rfl⟩, hy⟩
  change ∃ (V : Set S) (K : Set (Chart ℝ b n)), IsOpen V ∧ v ∈ V ∧
    IsCompact K ∧ p '' V ⊆ K ∧ K ⊆ p '' W ∧ IsOpen ((p '' V) ∩ cf31A8CornerStrict C)
  refine ⟨V, p '' Krel, hVo, hvK, hK.image continuous_subtype_val, ?_, ?_, ?_⟩
  · exact Set.image_mono (f := p) interior_subset
  · exact Set.image_mono (f := p) hKW
  · rw [he]
    exact hO.inter (cf31A8CornerStrict_open C)

end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end

#print axioms HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.cf31A8CornerSector_closed
#print axioms HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.cf31A8CornerStrict_open
#print axioms HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.cf31A8CornerChart_shrink31
