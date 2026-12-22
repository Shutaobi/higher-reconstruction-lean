import HigherReconstruction.DiagonalAngularStarRealTwoProduct

noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.RealTwo
open MeasureTheory

def lower : Set (ℝ × ℝ) := {z | z.1 < z.2}
def lowerKernel : ℝ × ℝ → ℝ := lower.indicator pairKernel

theorem lowerKernel_integrable : Integrable lowerKernel pairVolume :=
  pairKernel_integrable.indicator (measurableSet_lt measurable_fst measurable_snd)

theorem lower_split :
    (fun z => lowerKernel z + lowerKernel z.swap) =ᵐ[pairVolume] pairKernel := by
  have h : ∀ᵐ z ∂pairVolume, z.1 ≠ z.2 := by
    apply ae_iff.2
    simpa only [ne_eq, not_not, collision] using collision_null
  filter_upwards [h] with z hz
  rcases lt_or_gt_of_ne hz with hlt | hgt
  · simp [lowerKernel, lower, hlt, not_lt_of_ge hlt.le]
  · simp [lowerKernel, lower, hgt, not_lt_of_ge hgt.le, pairKernel, mul_comm]

theorem lower_integral_double :
    (∫ z, lowerKernel z ∂pairVolume) + (∫ z, lowerKernel z ∂pairVolume) = (2 * Real.pi) ^ 2 := by
  have hSwap : Integrable (fun z : ℝ × ℝ => lowerKernel z.swap) pairVolume := by
    change Integrable (lowerKernel ∘ Prod.swap) pairVolume
    exact lowerKernel_integrable.swap
  have hAdd :
      (∫ z : ℝ × ℝ, lowerKernel z + lowerKernel z.swap ∂pairVolume) =
        (∫ z : ℝ × ℝ, lowerKernel z ∂pairVolume) +
          (∫ z : ℝ × ℝ, lowerKernel z.swap ∂pairVolume) :=
    MeasureTheory.integral_add (f := lowerKernel) (g := fun z : ℝ × ℝ => lowerKernel z.swap)
      lowerKernel_integrable hSwap
  have hSwapIntegral :
      (∫ z : ℝ × ℝ, lowerKernel z.swap ∂pairVolume) =
        (∫ z : ℝ × ℝ, lowerKernel z ∂pairVolume) :=
    MeasureTheory.integral_prod_swap lowerKernel
  calc
    _ = ∫ z, lowerKernel z + lowerKernel z.swap ∂pairVolume :=
      (hAdd.trans (congrArg (fun a : ℝ => (∫ z : ℝ × ℝ, lowerKernel z ∂pairVolume) + a)
        hSwapIntegral)).symm
    _ = ∫ z, pairKernel z ∂pairVolume := integral_congr_ae lower_split
    _ = _ := pairKernel_integral

theorem lower_normalized :
    (∫ z, lowerKernel z ∂pairVolume) / (2 * Real.pi) ^ 2 = (2 : ℝ)⁻¹ := by
  let a := ∫ z, lowerKernel z ∂pairVolume
  change a / (2 * Real.pi) ^ 2 = (2 : ℝ)⁻¹
  calc
    _ = ((a + a) / (2 * Real.pi) ^ 2) / 2 := by ring
    _ = (1 : ℝ) / 2 := by
      rw [show a + a = (2 * Real.pi) ^ 2 from lower_integral_double,
        div_self (pow_ne_zero 2 RealAxis.tau_pos.ne')]
    _ = _ := one_div _

#print axioms lower_split
#print axioms lower_integral_double
#print axioms lower_normalized
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.RealTwo
end
