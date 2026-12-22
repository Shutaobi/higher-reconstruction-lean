import Mathlib.Topology.Order.Basic

/-! The original near-face small positive normal filter is not bottom.
A genuine small positive offset with zero normal velocity meets every
neighborhood, using the already installed ordered-topology interval
basis. No extra analytical dependencies are needed. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
open scoped Topology
universe z
variable {K : Type z} [LinearOrder K] [Zero K] [NoMinOrder K]
  [TopologicalSpace K] [OrderTopology K] [DenselyOrdered K]
set_option maxHeartbeats 1150000
set_option synthInstance.maxHeartbeats 140000

theorem cfActualPositiveNormal_neBot31 (δ : K) (hδ : 0 < δ) :
    (𝓝[{t : K × K | 0<t.1 ∧ t.1<δ}] ((0,0) : K × K)).NeBot := by
  apply mem_closure_iff_nhdsWithin_neBot.mp
  apply mem_closure_iff_nhds.mpr
  intro U hU
  let f (s : K) := (s,(0:K))
  have hf : Continuous f := continuous_id.prodMk continuous_const
  have hc : ContinuousAt f (0:K) := hf.continuousAt
  have hU' : f ⁻¹' U ∈ 𝓝 (0:K) := hc.preimage_mem_nhds hU
  obtain ⟨l,u,hu,huU⟩ := (mem_nhds_iff_exists_Ioo_subset' (exists_lt (0:K)) ⟨δ,hδ⟩).mp hU'
  obtain ⟨s,hs0,hs⟩ := exists_between (lt_min hu.2 hδ)
  have hu' : s < u := hs.trans_le (min_le_left _ _)
  have hδ' : s < δ := hs.trans_le (min_le_right _ _)
  exact ⟨f s, ⟨huU ⟨hu.1.trans hs0,hu'⟩,⟨hs0,hδ'⟩⟩⟩

#print axioms cfActualPositiveNormal_neBot31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
