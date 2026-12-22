import HigherReconstruction.DiagonalSection31CFOriginalA5AngularPrimitive31
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Genuine ambient C² primitive of the same normalized original
circle one-form, on a single chart neighborhood. Unit radius is
needed only on the relative sector where we read the one-form;
we do not suppose an arbitrary ambient extension is S¹-valued.
The remaining exterior derivative and global oriented boundary
assembly are separate from this statement. -/
noncomputable section
open scoped Topology
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle

theorem cf31NormalizedCircleSlope_fderiv31
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (second : Bool) {Θ : E → ℝ × ℝ} {y : E}
    (L : E →L[ℝ] (ℝ × ℝ)) (hL : HasFDerivAt Θ L y)
    (hunit : radius (Θ y) = 1)
    (hn : (if second then (Θ y).2 else (Θ y).1) ≠ 0) :
    ∀ v : E, fderiv ℝ (fun x => cf31NormalizedCircleSlope31 second (Θ x)) y v =
      cf31CircleForm (Θ y) (L v) / (2*Real.pi) := by
  have hΦ : DifferentiableAt ℝ (fun x => cf31NormalizedCircleSlope31 second (Θ x)) y := by
    have h₁D : DifferentiableAt ℝ (fun z : E => (Θ z).1) y := hL.fst.differentiableAt
    have h₂D : DifferentiableAt ℝ (fun z : E => (Θ z).2) y := hL.snd.differentiableAt
    cases second
    · have h₁ : (Θ y).1 ≠ 0 := by simpa using hn
      have hq : DifferentiableAt ℝ (fun z : E => (Θ z).2 / (Θ z).1) y := by
        simpa only [div_eq_mul_inv] using h₂D.fun_mul (h₁D.fun_inv h₁)
      have hr : DifferentiableAt ℝ (fun z : E => Real.arctan ((Θ z).2 / (Θ z).1)) y :=
        hq.arctan
      simpa only [cf31NormalizedCircleSlope31,Bool.false_eq_true,if_false,div_eq_mul_inv] using
        hr.mul_const ((2*Real.pi)⁻¹)
    · have h₂ : (Θ y).2 ≠ 0 := by simpa using hn
      have hq : DifferentiableAt ℝ (fun z : E => (Θ z).1 / (Θ z).2) y := by
        simpa only [div_eq_mul_inv] using h₁D.fun_mul (h₂D.fun_inv h₂)
      have hr : DifferentiableAt ℝ (fun z : E => -Real.arctan ((Θ z).1 / (Θ z).2)) y :=
        hq.arctan.fun_neg
      simpa only [cf31NormalizedCircleSlope31,Bool.true_eq,if_true,div_eq_mul_inv] using
        hr.mul_const ((2*Real.pi)⁻¹)
  intro v
  have hline : HasDerivAt (fun t : ℝ => y + t • v) v 0 :=
    (hasDerivAt_const_add_iff y).mpr (by
      simpa only [one_smul] using HasDerivAt.smul_const (hasDerivAt_id' (0:ℝ)) v)
  have h0 : y+(0:ℝ) • v = y := by rw [zero_smul,add_zero]
  have hΘline : HasDerivAt (fun t : ℝ => Θ (y+t • v)) (L v) 0 :=
    HasFDerivAt.comp_hasDerivAt_of_eq (0:ℝ) hL hline h0.symm
  have hΦline : HasDerivAt (fun t : ℝ => cf31NormalizedCircleSlope31 second (Θ (y+t • v)))
      (fderiv ℝ (fun x => cf31NormalizedCircleSlope31 second (Θ x)) y v) 0 :=
    HasFDerivAt.comp_hasDerivAt_of_eq (0:ℝ) hΦ.hasFDerivAt hline h0.symm
  have hunit' : radius (Θ (y+(0:ℝ) • v)) = 1 := by rw [h0]; exact hunit
  have hn' : (if second then (Θ (y+(0:ℝ) • v)).2 else (Θ (y+(0:ℝ) • v)).1) ≠ 0 := by
    rw [h0]
    exact hn
  have h := cf31NormalizedCircleSlope_hasDerivAt31 second hΘline hunit' hn'
  exact hΦline.deriv.symm.trans (by simpa only [h0] using h.deriv)

theorem cf31OriginalA5Circle_hasLocalC2Primitive31
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Θ : E → ℝ × ℝ} {x : E} (hΘ : ContDiffAt ℝ 2 Θ x) (hx : radius (Θ x) = 1) :
    ∃ a : E → ℝ, ContDiffAt ℝ 2 a x ∧
      ∀ᶠ y in 𝓝 x, radius (Θ y) = 1 →
        ∀ (L : E →L[ℝ] (ℝ × ℝ)), HasFDerivAt Θ L y →
        ∀ v : E, fderiv ℝ a y v = cf31CircleForm (Θ y) (L v) / (2*Real.pi) := by
  have ho : IsOpen {r : ℝ | r ≠ 0} := isClosed_singleton.isOpen_compl
  by_cases h : (Θ x).1 ≠ 0
  · refine ⟨fun y => cf31NormalizedCircleSlope31 false (Θ y),?_,?_⟩
    · simpa only [cf31NormalizedCircleSlope31,Bool.false_eq_true,if_false] using
        ((hΘ.snd.div hΘ.fst h).arctan.div_const (2*Real.pi))
    · have hn : ∀ᶠ y in 𝓝 x, (Θ y).1 ≠ 0 :=
        (continuous_fst.continuousAt.comp hΘ.continuousAt).eventually (ho.mem_nhds h)
      filter_upwards [hn] with y hy hu L hL
      exact cf31NormalizedCircleSlope_fderiv31 false L hL hu (by simpa using hy)
  · have h₁ : (Θ x).1 = 0 := not_ne_iff.mp h
    have h₂ : (Θ x).2 ≠ 0 := by
      intro h₂
      have e : (0:ℝ) = 1 := by simpa only [radius,h₁,h₂,zero_mul,add_zero] using hx
      exact zero_ne_one e
    refine ⟨fun y => cf31NormalizedCircleSlope31 true (Θ y),?_,?_⟩
    · simpa only [cf31NormalizedCircleSlope31,Bool.true_eq,if_true] using
        ((hΘ.fst.div hΘ.snd h₂).arctan.neg.div_const (2*Real.pi))
    · have hn : ∀ᶠ y in 𝓝 x, (Θ y).2 ≠ 0 :=
        (continuous_snd.continuousAt.comp hΘ.continuousAt).eventually (ho.mem_nhds h₂)
      filter_upwards [hn] with y hy hu L hL
      exact cf31NormalizedCircleSlope_fderiv31 true L hL hu (by simpa using hy)

#print axioms cf31NormalizedCircleSlope_fderiv31
#print axioms cf31OriginalA5Circle_hasLocalC2Primitive31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
end
