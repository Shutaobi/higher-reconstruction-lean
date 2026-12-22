import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod

noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.RealTwoAerial
open Set MeasureTheory

/- These are actual product Lebesgue majorants. The file deliberately
has no graph or abstract analytic witness as an input. -/
def halfAxis (x : ℝ) : ℝ :=
  if |x| < 1 then |x| ^ (-(1 / 2 : ℝ)) else 0

private theorem integrable_even_positive {f : ℝ → ℝ} (he : ∀ x : ℝ, f (-x) = f x)
    (hp : IntegrableOn f (Ioi (0 : ℝ)) volume) : Integrable f volume := by
  let neg : ℝ ≃ᵐ ℝ := MeasurableEquiv.neg ℝ
  have hneg : MeasurePreserving neg volume volume := Measure.measurePreserving_neg volume
  have hn := (hneg.integrableOn_comp_preimage neg.measurableEmbedding
    (f := f) (s := Ioi (0 : ℝ))).2 hp
  have hpre : neg ⁻¹' Ioi (0 : ℝ) = Iio 0 := by
    ext x
    change (0 < -x) ↔ x < 0
    constructor <;> intro h <;> linarith
  rw [hpre] at hn
  have left : IntegrableOn f (Iio (0 : ℝ)) volume :=
    hn.congr_fun (fun x _ => he x) measurableSet_Iio
  have right : IntegrableOn f (Ici (0 : ℝ)) volume :=
    hp.congr_set_ae Ioi_ae_eq_Ici.symm
  have union := left.union right
  rw [Iio_union_Ici] at union
  exact integrableOn_univ.mp union

theorem halfAxis_integrable : Integrable halfAxis volume := by
  apply integrable_even_positive
  · intro x
    simp only [halfAxis, abs_neg]
  · let power := fun x : ℝ => x ^ (-(1 / 2 : ℝ))
    have hp : IntegrableOn power (Ioo (0 : ℝ) 1) volume :=
      (intervalIntegral.integrableOn_Ioo_rpow_iff (s := -(1 / 2 : ℝ))
        (t := 1) zero_lt_one).2 (by norm_num)
    have hi : IntegrableOn ((Ioo (0 : ℝ) 1).indicator power) (Ioi (0 : ℝ)) volume :=
      (hp.integrable_indicator measurableSet_Ioo).integrableOn
    apply hi.congr_fun _ measurableSet_Ioi
    intro x hx
    have hx0 : 0 < x := hx
    by_cases h : x < 1
    · rw [Set.indicator_of_mem (mem_Ioo.mpr ⟨hx0, h⟩), halfAxis, abs_of_pos hx0, if_pos h]
    · have hn : x ∉ Ioo (0 : ℝ) 1 := fun hm => h hm.2
      rw [Set.indicator_of_notMem hn, halfAxis, abs_of_pos hx0, if_neg h]

theorem near_product_integrable :
    Integrable (fun p : ℝ × ℝ => 4 * (halfAxis p.1 * halfAxis (p.2 - 1)))
      ((volume : Measure ℝ).prod volume) := by
  have hshift : Integrable (fun t : ℝ => halfAxis (t - 1)) volume :=
    (measurePreserving_sub_right (volume : Measure ℝ) (1 : ℝ)).integrable_comp_of_integrable
      halfAxis_integrable
  exact (halfAxis_integrable.mul_prod hshift).const_mul 4

theorem halfPower_factor (x t : ℝ) :
    4 / Real.sqrt (|x| * |t|) =
      4 * (|x| ^ (-(1 / 2 : ℝ)) * |t| ^ (-(1 / 2 : ℝ))) := by
  rw [Real.sqrt_mul (abs_nonneg x), Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
    Real.rpow_neg (abs_nonneg x), Real.rpow_neg (abs_nonneg t)]
  simp only [div_eq_mul_inv, mul_inv]

theorem tail_radial_integrable :
    Integrable (fun p : ℝ × ℝ => 128 * (1 + ‖p‖) ^ (-(3 : ℝ)))
      ((volume : Measure ℝ).prod volume) := by
  have hdim : (Module.finrank ℝ (ℝ × ℝ) : ℝ) < 3 := by
    rw [Module.finrank_prod, Module.finrank_self]
    norm_num
  exact (integrable_one_add_norm (μ := (volume : Measure ℝ).prod volume) hdim).const_mul 128

#print axioms halfAxis_integrable
#print axioms near_product_integrable
#print axioms halfPower_factor
#print axioms tail_radial_integrable
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.RealTwoAerial
end
