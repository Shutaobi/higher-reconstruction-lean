import HigherReconstruction.D5Bracket
import Mathlib.Tactic.Abel

/-! # A first-variation orbit without an exponential assumption -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal
open HigherReconstruction.D5Log
open HigherReconstruction.D5Log.Contact
open MvPowerSeries (C)
variable {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
theorem Tjet_smul {a : J K} (k : K) (ha : a ∈ Tjet) : k • a ∈ Tjet := by
  rw [show k • a = algebraMap K (J K) k * a from Algebra.smul_def k a]
  exact Ideal.mul_mem_left _ _ ha

theorem half_zero (a : J K) (ha : a + a = 0) : a = 0 := by
  rw [← two_smul K a] at ha
  exact (smul_eq_zero_iff_right (by norm_num : (2 : K) ≠ 0)).mp ha

theorem delta_jet_nonmem : π (δ : S K) ∉ Tjet :=
  fun h => delta_not_mem (Tjet_lift h)

namespace Tangent
variable {g : Module.End K (J K)} (h : Tangent g)
include h

theorem affine_diff (a : J K) (ha : g (g a - a) = g a - a) :
    logOp g 23 a = g a - a :=
  h.contact.log_affine (by abel) ha

theorem step_log {a b : J K} {c c' : K}
    (he : g (a + c • b) = a + c' • b)
    (hb : g (g b - b) = g b - b) :
    logOp g 23 a + logOp g 23 a =
      ((c'-c) • b - c • (g b - b)) + ((c'-c) • b - c • (g b - b)) -
      (c'-c) • (g b - b) := by
  rw [map_add, map_smul] at he
  have h1 : g a = a + ((c'-c) • b - c • (g b - b)) := by
    rw [eq_sub_of_add_eq he, sub_smul, smul_sub]
    abel
  have h2 : g ((c'-c) • b - c • (g b - b)) =
      ((c'-c) • b - c • (g b - b)) + (c'-c) • (g b - b) := by
    rw [map_sub, map_smul, map_smul, hb, smul_sub (c'-c)]
    abel
  exact h.contact.log_quadratic h1 h2 (by rw [map_smul, hb])

omit [CharZero K] in
theorem δ_fixed_difference : g (g (π δ) - π δ) = g (π δ) - π δ := by
  obtain ⟨e,he,hh⟩ := h.raises 21 δ δ_weight
  rw [← hh]
  exact h.fix22 he

omit [CharZero K] in
theorem jetV_δ_difference : jetV (g (π δ) - π δ) = 0 := by
  obtain ⟨e,he,hh⟩ := h.raises 21 δ δ_weight
  rw [← hh]
  exact jetV_high (W_anti (by decide : 18 ≤ 22) he)

theorem delta_contact (hz : jetV (logOp g 23 (π H)) = 0) :
    g (π δ) - π δ ∈ Tjet := by
  have hk : logOp g 23 (π residual) = 0 := by
    exact h.contact.log_affine (by rw [h.fix22 residual_weight, add_zero]) (map_zero g)
  have hδ : logOp g 23 (π δ) ∈ Tjet := by
    rw [δ_jet, h.contact.log_add, hk, add_zero]
    exact derivative_contact (L := logOp g 23) h.relative hz
  rwa [h.affine_diff _ h.δ_fixed_difference] at hδ

theorem firstVariation {c c' : K}
    (he : g (π H + c • π δ) = π H + c' • π δ) : c = c' := by
  have hq := h.step_log he h.δ_fixed_difference
  have hz : jetV (logOp g 23 (π H)) = 0 := by
    apply half_zero
    have hv := congrArg jetV hq
    have hd : jetV (π (δ : S K)) = 0 :=
      jetV_high (W_anti (by decide : 18 ≤ 21) δ_weight)
    simpa only [jetV_add, jetV_sub, jetV_smul, hd, h.jetV_δ_difference,
      smul_zero, sub_zero, add_zero] using hv
  have hd := h.delta_contact hz
  have hm := Ideal.add_mem _ h.logH h.logH
  rw [hq] at hm
  have hk := Ideal.add_mem _ hm (Tjet_smul (c'-c) hd)
  rw [sub_add_cancel] at hk
  have hs := Ideal.add_mem _ hk (Ideal.add_mem _ (Tjet_smul c hd) (Tjet_smul c hd))
  have hc : ((2 : K) * (c'-c)) • π (δ : S K) ∈ Tjet := by
    rw [mul_smul, two_smul]
    convert hs using 1
    abel
  by_contra hne
  have hu : (2 : K) * (c'-c) ≠ 0 :=
    mul_ne_zero (by norm_num) (sub_ne_zero.mpr (Ne.symm hne))
  have ht := Tjet_smul ((2 : K) * (c'-c))⁻¹ hc
  rw [← mul_smul, inv_mul_cancel₀ hu, one_smul] at ht
  exact delta_jet_nonmem ht

end Tangent
end HigherReconstruction.D5Contact.Formal

