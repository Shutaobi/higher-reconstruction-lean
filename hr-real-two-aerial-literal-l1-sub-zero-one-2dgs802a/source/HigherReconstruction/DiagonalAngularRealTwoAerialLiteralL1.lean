import HigherReconstruction.DiagonalAngularRealTwoAerialBounds
import HigherReconstruction.DiagonalAngularRealTwoAerialMajorants

noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.RealTwoAerial
open Set MeasureTheory Filter

def planarVolume : MeasureTheory.Measure (ℝ × ℝ) := (volume : MeasureTheory.Measure ℝ).prod volume

def densityOnPairs (p : ℝ × ℝ) : ℝ := density p.1 p.2

def chartDensity : ℝ × ℝ → ℝ := literalDomain.indicator densityOnPairs

private def middleBox : Set (ℝ × ℝ) := Icc (-2 : ℝ) 2 ×ˢ Icc (-2 : ℝ) 2

private def nearTerm (p : ℝ × ℝ) : ℝ := 4 * (halfAxis p.1 * halfAxis (p.2 - 1))

private def middleTerm : ℝ × ℝ → ℝ := middleBox.indicator (fun _ => 32)

private def tailTerm (p : ℝ × ℝ) : ℝ := 128 * (1 + ‖p‖) ^ (-(3 : ℝ))

private def totalMajorant (p : ℝ × ℝ) : ℝ :=
  nearTerm p + middleTerm p + tailTerm p

theorem literalDomain_measurable : MeasurableSet literalDomain := by
  have h₁ : MeasurableSet {p : ℝ × ℝ | (0 : ℝ) < p.2} :=
    measurableSet_lt measurable_const measurable_snd
  have h₂ : MeasurableSet ({(0, 1)}ᶜ : Set (ℝ × ℝ)) :=
    (measurableSet_singleton _).compl
  exact h₁.inter h₂

private theorem densityOnPairs_measurable : Measurable densityOnPairs := by
  unfold densityOnPairs density radMinus radPlus
  fun_prop

private theorem box_measurable : MeasurableSet middleBox :=
  measurableSet_Icc.prod measurableSet_Icc

private theorem middle_integrable : Integrable middleTerm planarVolume := by
  have hf : planarVolume middleBox ≠ ⊤ := by
    rw [planarVolume, middleBox, MeasureTheory.Measure.prod_prod]
    have h : (volume : MeasureTheory.Measure ℝ) (Icc (-2 : ℝ) 2) ≠ ⊤ :=
      measure_Icc_lt_top.ne
    exact ENNReal.mul_ne_top h h
  exact (integrableOn_const (C := (32 : ℝ)) hf).integrable_indicator box_measurable

private theorem majorant_integrable : Integrable totalMajorant planarVolume :=
  (near_product_integrable.add middle_integrable).add tail_radial_integrable

private theorem halfAxis_nonneg (x : ℝ) : 0 ≤ halfAxis x := by
  unfold halfAxis
  split
  · exact Real.rpow_nonneg (abs_nonneg x) _
  · exact le_rfl

private theorem near_nonneg (p : ℝ × ℝ) : 0 ≤ nearTerm p :=
  mul_nonneg (by norm_num) (mul_nonneg (halfAxis_nonneg p.1) (halfAxis_nonneg (p.2 - 1)))

private theorem middle_nonneg (p : ℝ × ℝ) : 0 ≤ middleTerm p := by
  unfold middleTerm
  by_cases hp : p ∈ middleBox
  · rw [Set.indicator_of_mem hp]
    norm_num
  · exact le_of_eq (Set.indicator_of_notMem hp _).symm

private theorem tail_nonneg (p : ℝ × ℝ) : 0 ≤ tailTerm p :=
  mul_nonneg (by norm_num) (Real.rpow_nonneg (by positivity) _)

private theorem tail_comparison (p : ℝ × ℝ) {r : ℝ} (hr : 2 ≤ r)
    (hx : |p.1| ≤ r) (hy : |p.2| ≤ r) :
    16 / r ^ 3 ≤ tailTerm p := by
  let b := 1 + ‖p‖
  have hb : 0 < b := by
    dsimp [b]
    positivity
  have hr0 : 0 < r := by linarith
  have hpb : b ≤ 2 * r := by
    change 1 + ‖p‖ ≤ 2 * r
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    have hmax := max_le hx hy
    linarith
  have hc : b ^ 3 ≤ (2 * r) ^ 3 := pow_le_pow_left₀ hb.le hpb 3
  have he : tailTerm p = 128 / b ^ 3 := by
    change 128 * b ^ (-(3 : ℝ)) = 128 / b ^ 3
    rw [Real.rpow_neg hb.le]
    change 128 * (b ^ ((3 : ℕ) : ℝ))⁻¹ = 128 / b ^ 3
    rw [Real.rpow_natCast, div_eq_mul_inv]
  rw [he]
  apply (div_le_div_iff₀ (pow_pos hr0 3) (pow_pos hb 3)).2
  nlinarith [mul_le_mul_of_nonneg_left hc (by norm_num : (0 : ℝ) ≤ 16)]

private theorem literal_pointwise_domination (p : ℝ × ℝ)
    (hx0 : p.1 ≠ 0) (hy1 : p.2 - 1 ≠ 0) :
    ‖chartDensity p‖ ≤ totalMajorant p := by
  have hn0 := near_nonneg p
  have hm0 := middle_nonneg p
  have ht0 := tail_nonneg p
  by_cases hp : p ∈ literalDomain
  · rw [chartDensity, Set.indicator_of_mem hp, Real.norm_eq_abs, densityOnPairs]
    let r := Real.sqrt (p.1 ^ 2 + p.2 ^ 2)
    have hr0 : 0 ≤ r := Real.sqrt_nonneg _
    have hrsq : r ^ 2 = p.1 ^ 2 + p.2 ^ 2 :=
      Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
    have hx : |p.1| ≤ r := (sq_le_sq₀ (abs_nonneg _) hr0).1 (by
      rw [sq_abs, hrsq]
      nlinarith [sq_nonneg p.2])
    have hy : |p.2| ≤ r := (sq_le_sq₀ (abs_nonneg _) hr0).1 (by
      rw [sq_abs, hrsq]
      nlinarith [sq_nonneg p.1])
    by_cases ht : 2 ≤ r
    · exact (tail_bound hp ht hrsq).trans ((tail_comparison p ht hx hy).trans (by
        unfold totalMajorant
        linarith))
    · by_cases hn : radMinus p.1 p.2 < 1 / 4
      · have hrad : p.1 ^ 2 + (p.2 - 1) ^ 2 < 1 / 4 := hn
        have hnx : |p.1| < 1 := (sq_lt_sq₀ (abs_nonneg _) zero_le_one).1 (by
          rw [sq_abs]
          nlinarith [sq_nonneg (p.2 - 1)])
        have hny : |p.2 - 1| < 1 := (sq_lt_sq₀ (abs_nonneg _) zero_le_one).1 (by
          rw [sq_abs]
          nlinarith [sq_nonneg p.1])
        calc
          _ ≤ 4 / Real.sqrt (|p.1| * |p.2 - 1|) := near_bound hp hx0 hy1
          _ = nearTerm p := by
            rw [halfPower_factor]
            simp only [nearTerm, halfAxis, if_pos hnx, if_pos hny]
          _ ≤ totalMajorant p := by
            unfold totalMajorant
            linarith
      · have hr2 : r ≤ 2 := le_of_lt (lt_of_not_ge ht)
        have hbx : |p.1| ≤ 2 := hx.trans hr2
        have hby : |p.2| ≤ 2 := hy.trans hr2
        have hbox : p ∈ middleBox :=
          ⟨abs_le.mp hbx, abs_le.mp hby⟩
        calc
          _ ≤ 32 := middle_bound hp hbx (le_of_not_gt hn)
          _ = middleTerm p := (Set.indicator_of_mem hbox (fun _ : ℝ × ℝ => (32 : ℝ))).symm
          _ ≤ totalMajorant p := by
            unfold totalMajorant
            linarith
  · rw [chartDensity, Set.indicator_of_notMem hp, norm_zero]
    exact add_nonneg (add_nonneg hn0 hm0) ht0

private theorem ae_off_axes : ∀ᵐ p ∂planarVolume, p.1 ≠ 0 ∧ p.2 - 1 ≠ 0 := by
  have hx : ∀ᵐ p ∂planarVolume, p.1 ≠ 0 := by
    apply ae_iff.mpr
    have e : {p : ℝ × ℝ | ¬p.1 ≠ 0} = ({0} : Set ℝ) ×ˢ (univ : Set ℝ) := by
      ext p
      simp
    rw [e, planarVolume, MeasureTheory.Measure.prod_prod, measure_singleton, zero_mul]
  have hy : ∀ᵐ p ∂planarVolume, p.2 - 1 ≠ 0 := by
    apply ae_iff.mpr
    have e : {p : ℝ × ℝ | ¬p.2 - 1 ≠ 0} = (univ : Set ℝ) ×ˢ ({1} : Set ℝ) := by
      ext p
      simp [sub_eq_zero]
    rw [e, planarVolume, MeasureTheory.Measure.prod_prod, measure_singleton, mul_zero]
  filter_upwards [hx, hy] with p h₁ h₂ using ⟨h₁, h₂⟩

theorem chartDensity_integrable : Integrable chartDensity planarVolume := by
  have hm : Measurable chartDensity := densityOnPairs_measurable.indicator literalDomain_measurable
  exact majorant_integrable.mono' hm.aestronglyMeasurable
    (ae_off_axes.mono fun p h => literal_pointwise_domination p h.1 h.2)

theorem literal_density_integrableOn : IntegrableOn densityOnPairs literalDomain planarVolume :=
  (integrable_indicator_iff literalDomain_measurable).1 chartDensity_integrable

#print axioms literalDomain_measurable
#print axioms chartDensity_integrable
#print axioms literal_density_integrableOn
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.RealTwoAerial
end
