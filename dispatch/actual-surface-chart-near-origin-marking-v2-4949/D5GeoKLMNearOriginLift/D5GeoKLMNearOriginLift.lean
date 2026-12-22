import HigherReconstruction.D5GeoKLM
import Mathlib.Topology.Algebra.MulAction

/-! KLM's local version does not give a global lift of the nonlinear
map. Only the equality in a neighbourhood of zero, directional
derivatives there, and continuity of radial paths are needed to
extract the global linear lift of an already graded transition. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Weyl.QuotientMap
open Filter Topology
universe u v
variable {K : Type u} [Field K] [TopologicalSpace K]
variable {B : Type v} (Q : QuotientMap K B)

def NearOriginFirstOrderLift (ρ : B ≃ B) : Prop :=
  ∃ (F : Vec K → Vec K) (L : GL K),
    (∀ᶠ v : Vec K in 𝓝 0, Q.proj (F v) = ρ (Q.proj v)) ∧
      ∀ v, Tendsto (fun s : K => s⁻¹ • (F (s • v) - F 0)) (𝓝[≠] 0) (𝓝 (L v))

theorem nearOriginFirstOrderLift_of_firstOrderLift (ρ : B ≃ B)
    (h : Q.FirstOrderLift ρ) : Q.NearOriginFirstOrderLift ρ := by
  obtain ⟨F, L, hF, hD⟩ := h
  exact ⟨F, L, Filter.Eventually.of_forall hF, hD⟩

def KLMNearOrigin (hol : (B ≃ B) → Prop) : Prop :=
  ∀ ρ, hol ρ → (∀ b, Q.regular (ρ b) ↔ Q.regular b) →
    (∀ b, Q.order (ρ b) = Q.order b) → Q.NearOriginFirstOrderLift ρ

theorem lifted_nearOrigin {hol : (B ≃ B) → Prop} (klm : Q.KLMNearOrigin hol)
    {ρ : B ≃ B} (hh : hol ρ) (h : ∀ b, Q.disc (ρ b) ↔ Q.disc b) :
    Q.NearOriginFirstOrderLift ρ := by
  refine klm ρ hh (fun b => ?_) (fun b => ?_)
  · rw [regular_iff, regular_iff, h]
  · by_cases hb : Q.disc b
    · rw [order, order, if_pos hb, if_pos ((h b).mpr hb)]
    · rw [order, order, if_neg hb, if_neg (mt (h b).mp hb)]

variable [TopologicalSpace B] [T2Space B]
variable [ContinuousSMul K (Vec K)] [(𝓝[≠] (0 : K)).NeBot]

theorem derivative_nearOrigin (hc : Continuous Q.proj) {ρ : B ≃ B} (hg : Q.Graded ρ)
    (hl : Q.NearOriginFirstOrderLift ρ) :
    ∃ L : GL K, (∀ v, Q.proj (L v) = ρ (Q.proj v)) ∧ Normalizes L := by
  obtain ⟨F, L, hF, hD⟩ := hl
  have hz := Q.zero_fibre (hF.self_of_nhds.trans (Q.graded_zero hg))
  have h (v : Vec K) : Q.proj (L v) = ρ (Q.proj v) := by
    have hv : Continuous (fun s : K => s • v) := continuous_id.smul continuous_const
    have hv₀ : Tendsto (fun s : K => s • v) (𝓝 (0 : K)) (𝓝 (0 : Vec K)) := by
      simpa only [zero_smul] using hv.tendsto (0 : K)
    have hv' : Tendsto (fun s : K => s • v) (𝓝[≠] (0 : K)) (𝓝 (0 : Vec K)) :=
      hv₀.mono_left nhdsWithin_le_nhds
    have hFv : ∀ᶠ s : K in 𝓝[≠] 0, Q.proj (F (s • v)) = ρ (Q.proj (s • v)) :=
      hv'.eventually hF
    have dv := hD v
    simp only [hz, sub_zero] at dv
    have a := (hc.tendsto (L v)).comp dv
    apply tendsto_nhds_unique a
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin, hFv] with s hs hFs
    have hs' : s ≠ 0 := hs
    change ρ (Q.proj v) = Q.proj (s⁻¹ • F (s • v))
    apply Q.scales hs'
    calc
      Q.dilation s (ρ (Q.proj v)) = ρ (Q.dilation s (Q.proj v)) := (hg s (Q.proj v)).symm
      _ = ρ (Q.proj (s • v)) := congrArg ρ (Q.homogeneous s v).symm
      _ = Q.proj (F (s • v)) := hFs.symm
      _ = Q.proj (s • (s⁻¹ • F (s • v))) := congrArg Q.proj (smul_inv_smul₀ hs' _).symm
      _ = Q.dilation s (Q.proj (s⁻¹ • F (s • v))) := Q.homogeneous _ _
  exact ⟨L, h, Q.lift_normalizes ρ L h⟩

#print axioms nearOriginFirstOrderLift_of_firstOrderLift
#print axioms lifted_nearOrigin
#print axioms derivative_nearOrigin
end HigherReconstruction.D5Contact.Formal.Geometry.Weyl.QuotientMap
