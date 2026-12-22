import HigherReconstruction.HRMarkedCFActualArgContinuous31
import Mathlib.Topology.Order.DenselyOrdered

/-! The actual positive-small-scale approach used for the near CF
chart is genuinely nontrivial in the ordered topology. The fixed
zero normal-tangent path is an explicit nontrivial source filter;
no appeal to an arbitrary topology is used to claim a boundary limit. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
open scoped Topology
universe z
variable {K : Type z} [LinearOrder K] [Zero K] [TopologicalSpace K] [OrderTopology K] [DenselyOrdered K]
set_option maxHeartbeats 1150000
set_option synthInstance.maxHeartbeats 140000

theorem cfActualPositiveNormal_neBot31 (δ : K) (hδ : 0 < δ) :
    (𝓝[{t : K × K | 0<t.1 ∧ t.1<δ}] ((0,0) : K × K)).NeBot := by
  letI : (𝓝[Set.Ioo (0:K) δ] (0:K)).NeBot := left_nhdsWithin_Ioo_neBot hδ
  let f (s : K) := (s,(0:K))
  have hf : Continuous f := continuous_id.prodMk continuous_const
  have h0 : Filter.Tendsto f (𝓝[Set.Ioo (0:K) δ] (0:K)) (𝓝 ((0,0) : K × K)) :=
    (hf.tendsto 0).mono_left nhdsWithin_le_nhds
  have hsets : Filter.Tendsto f (𝓝[Set.Ioo (0:K) δ] (0:K))
      (Filter.principal {t : K × K | 0<t.1 ∧ t.1<δ}) := by
    apply Filter.tendsto_principal.mpr
    filter_upwards [self_mem_nhdsWithin (a := (0:K)) (s := Set.Ioo (0:K) δ)] with s hs
    exact hs
  exact (Filter.tendsto_inf.mpr ⟨h0,hsets⟩).neBot

#print axioms cfActualPositiveNormal_neBot31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
