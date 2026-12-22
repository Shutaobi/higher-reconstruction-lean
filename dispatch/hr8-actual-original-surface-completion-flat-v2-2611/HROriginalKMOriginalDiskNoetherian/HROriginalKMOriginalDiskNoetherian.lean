import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.RingTheory.MvPowerSeries.Inverse
import Mathlib.RingTheory.Noetherian.Basic

/-! A direct certified argument for the exact disk K[[t]] used by
the original arc. The smallest nonzero order of an ideal gives a
generator: its remaining factor has nonzero constant coefficient. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMOriginalDiskNoetherian

open PowerSeries
universe u
variable (K : Type u) [Field K]

private theorem disk_order_dvd (a b : PowerSeries K) (ha : a ≠ 0) (h : a.order.toNat ≤ b.order.toNat) :
    a ∣ b := by
  have hunit : IsUnit (divXPowOrder a) := by
    change IsUnit (divXPowOrder a : MvPowerSeries Unit K)
    apply MvPowerSeries.isUnit_iff_constantCoeff.mpr
    change IsUnit (PowerSeries.constantCoeff (divXPowOrder a))
    exact Ne.isUnit (fun z => ha (constantCoeff_divXPowOrder_eq_zero_iff.mp z))
  obtain ⟨u, hu⟩ := hunit
  let z : PowerSeries K := X ^ a.order.toNat
  have ha' : z * divXPowOrder a = a := X_pow_order_mul_divXPowOrder
  have haz : a ∣ z := by
    refine ⟨↑u⁻¹, ?_⟩
    calc
      z = z * (divXPowOrder a * (↑u⁻¹ : PowerSeries K)) := by rw [← hu]; simp
      _ = a * ↑u⁻¹ := by rw [← mul_assoc, ha']
  have hb : (X : PowerSeries K) ^ b.order.toNat ∣ b := X_pow_order_dvd
  exact haz.trans ((pow_dvd_pow (X : PowerSeries K) h).trans hb)

theorem actualD5OriginalDisk_noetherian : IsNoetherianRing (PowerSeries K) := by
  classical
  refine isNoetherianRing_iff.mpr ⟨fun I => ?_⟩
  by_cases hz : ∀ a : PowerSeries K, a ∈ I → a = 0
  · have hbot : I = ⊥ := le_antisymm (fun a ha => by rw [hz a ha]; exact Ideal.zero_mem _) bot_le
    rw [hbot]
    exact Submodule.fg_bot
  · have he : ∃ n : ℕ, ∃ a : PowerSeries K, a ∈ I ∧ a ≠ 0 ∧ a.order.toNat = n := by
      push_neg at hz
      obtain ⟨a, ha, ha'⟩ := hz
      exact ⟨a.order.toNat, a, ha, ha', rfl⟩
    obtain ⟨a, ha, ha', ha_min⟩ := Nat.find_spec he
    apply Submodule.fg_def.mpr
    refine ⟨{a}, Set.finite_singleton a, ?_⟩
    change Ideal.span ({a} : Set (PowerSeries K)) = I
    refine le_antisymm (Ideal.span_le.mpr (by simpa only [Set.singleton_subset_iff] using ha)) ?_
    intro b hb
    apply Ideal.mem_span_singleton.mpr
    by_cases hb' : b = 0
    · rw [hb']; exact dvd_zero a
    · have hle : Nat.find he ≤ b.order.toNat := Nat.find_min' he ⟨b, hb, hb', rfl⟩
      exact disk_order_dvd K a b ha' (ha_min.trans_le hle)

#print axioms actualD5OriginalDisk_noetherian
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMOriginalDiskNoetherian
