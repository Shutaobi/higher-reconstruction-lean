import HigherReconstruction.DiagonalSection31CFOriginalA8CornerSectorShrink31
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.Neighborhoods

/-! Every point of the actual CF corner sector, also after restriction
to an ambient open neighborhood, is approached through the exact
strict chart. This is a property of the model sector; it supplies
no compactification and no new angle map. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
open Filter Topology

variable {b n : ℕ}

theorem cf31A8CornerSector_subset_closureStrict31 (C : Finset (Slot b n)) :
    cf31A8CornerSector C ⊆ closure (cf31A8CornerStrict C) := by
  intro y hy
  apply mem_closure_iff.2
  intro O hO hyo
  let γ : ℝ → Chart ℝ b n := fun t k => y k + t
  have hc : Continuous γ := continuous_pi (fun k => continuous_const.add continuous_id)
  have hγ : γ 0 = y := by
    funext k
    exact add_zero (y k)
  have hlim : Tendsto γ (𝓝 (0 : ℝ)) (𝓝 y) := by
    rw [← hγ]
    exact hc.continuousAt
  have hN : ∀ᶠ t in 𝓝[Set.Ioi (0 : ℝ)] 0, γ t ∈ O :=
    nhdsWithin_le_nhds (hlim (hO.mem_nhds hyo))
  have hI : ∀ᶠ t in 𝓝[Set.Ioi (0 : ℝ)] 0, t ∈ Set.Ioi (0 : ℝ) :=
    self_mem_nhdsWithin
  letI : NeBot (𝓝[Set.Ioi (0 : ℝ)] 0) := nhdsWithin_Ioi_neBot le_rfl
  obtain ⟨t, htO, ht⟩ := (hN.and hI).exists
  refine ⟨γ t, htO, ?_⟩
  intro k hk
  exact add_pos_of_nonneg_of_pos (hy k hk) ht

theorem cf31A8CornerSector_openPart_subset_closureStrict31
    (C : Finset (Slot b n)) (O : Set (Chart ℝ b n)) (hO : IsOpen O) :
    O ∩ cf31A8CornerSector C ⊆ closure (O ∩ cf31A8CornerStrict C) := by
  intro y hy
  exact hO.inter_closure ⟨hy.1, cf31A8CornerSector_subset_closureStrict31 C hy.2⟩

end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end

#print axioms HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.cf31A8CornerSector_subset_closureStrict31
#print axioms HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.cf31A8CornerSector_openPart_subset_closureStrict31
