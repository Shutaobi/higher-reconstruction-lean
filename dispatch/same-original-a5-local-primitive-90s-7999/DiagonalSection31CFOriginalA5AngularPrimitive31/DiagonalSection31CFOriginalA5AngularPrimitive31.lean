import HigherReconstruction.DiagonalSection31CFPrintedEdgeCirclePullback31
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-! Local primitives for the actual circle form used by the printed harmonic
phase.  The choice is one of the two coordinate slope charts, fixed on a
neighborhood, not a global argument.  No compactification, orientability or
Stokes statement is asserted. -/
noncomputable section
open scoped Topology

namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle

private theorem cf31UnitSlopeCancel31 (a b w : ℝ) (ha : a ≠ 0)
    (hu : a * a + b * b = 1) :
    (1 / (1 + (b / a) ^ 2)) * (w / a ^ 2) = w := by
  have hsq : (b / a) ^ 2 * a ^ 2 = b * b := calc
    _ = (b / a * a) ^ 2 := (mul_pow _ _ _).symm
    _ = b ^ 2 := congrArg (fun x : ℝ => x ^ 2) (div_mul_cancel₀ b ha)
    _ = b * b := pow_two b
  have hprod : (1 + (b / a) ^ 2) * a ^ 2 = 1 := calc
    _ = a * a + b * b := by rw [add_mul, one_mul, hsq, pow_two]
    _ = 1 := hu
  have hn : (1 + (b / a) ^ 2) ≠ 0 :=
    ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg (b / a)))
  have hscale : 1 / (1 + (b / a) ^ 2) = a ^ 2 := (div_eq_iff hn).2 (calc
    1 = (1 + (b / a) ^ 2) * a ^ 2 := hprod.symm
    _ = a ^ 2 * (1 + (b / a) ^ 2) := mul_comm _ _)
  calc
    _ = (w / a ^ 2) * a ^ 2 := by rw [hscale, mul_comm]
    _ = w := div_mul_cancel₀ w (pow_ne_zero 2 ha)

private theorem cf31ArctanUnitSlope31 {a b : ℝ → ℝ} {t da db : ℝ}
    (ha : HasDerivAt a da t) (hb : HasDerivAt b db t) (hn : a t ≠ 0)
    (hu : a t * a t + b t * b t = 1) :
    HasDerivAt (fun s : ℝ => Real.arctan (b s / a s))
      (db * a t - b t * da) t := by
  have h : HasDerivAt (fun s : ℝ => Real.arctan (b s / a s))
      ((1 / (1 + (b t / a t) ^ 2)) * ((db * a t - b t * da) / (a t) ^ 2)) t := by
    simpa only [Function.comp_def, one_div] using
      (Real.hasDerivAt_arctan (b t / a t)).comp t (hb.div ha hn)
  exact h.congr_deriv (cf31UnitSlopeCancel31 (a t) (b t) _ hn hu)

/-- On x ≠ 0 use atan(y/x); on y ≠ 0 use -atan(x/y).
Both use the original ordered angular orientation and the CF normalization. -/
def cf31NormalizedCircleSlope31 (second : Bool) (z : ℝ × ℝ) : ℝ :=
  (if second then -Real.arctan (z.1 / z.2) else Real.arctan (z.2 / z.1)) /
    (2 * Real.pi)

theorem cf31NormalizedCircleSlope_hasDerivAt31 (second : Bool)
    {f : ℝ → ℝ × ℝ} {t : ℝ} {v : ℝ × ℝ} (hf : HasDerivAt f v t)
    (hu : radius (f t) = 1) (hn : (if second then (f t).2 else (f t).1) ≠ 0) :
    HasDerivAt (fun s : ℝ => cf31NormalizedCircleSlope31 second (f s))
      (cf31CircleForm (f t) v / (2 * Real.pi)) t := by
  have ha : HasDerivAt (fun s : ℝ => (f s).1) v.1 t :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt).comp_hasDerivAt t hf
  have hb : HasDerivAt (fun s : ℝ => (f s).2) v.2 t :=
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt).comp_hasDerivAt t hf
  change (f t).1 * (f t).1 + (f t).2 * (f t).2 = 1 at hu
  cases second with
  | false =>
    have hn' : (f t).1 ≠ 0 := by simpa using hn
    have hv : v.2 * (f t).1 - (f t).2 * v.1 = cf31CircleForm (f t) v := by
      unfold cf31CircleForm
      rw [mul_comm v.2]
    have h := (cf31ArctanUnitSlope31 ha hb hn' hu).congr_deriv hv
    simpa only [cf31NormalizedCircleSlope31, Bool.false_eq_true, if_false]
      using h.div_const (2 * Real.pi)
  | true =>
    have hn' : (f t).2 ≠ 0 := by simpa using hn
    have hnu : (f t).2 * (f t).2 + (f t).1 * (f t).1 = 1 := (add_comm _ _).trans hu
    have hv : -(v.1 * (f t).2 - (f t).1 * v.2) = cf31CircleForm (f t) v := by
      unfold cf31CircleForm
      ring
    have h := (HasDerivAt.fun_neg (cf31ArctanUnitSlope31 hb ha hn' hnu)).congr_deriv hv
    simpa only [cf31NormalizedCircleSlope31, Bool.true_eq, if_true]
      using h.div_const (2 * Real.pi)

/-- A single local slope chart suffices for every valid point and direction
near the prescribed phase value. The unit and derivative hypotheses are
imposed only at the points where the form is evaluated, allowing restriction
to an actual corner chart. -/
theorem cf31NormalizedCircle_hasLocalPrimitive31
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Θ : E → ℝ × ℝ} {x : E} (hΘ : ContinuousAt Θ x) (hx : radius (Θ x) = 1) :
    ∃ second : Bool, ∀ᶠ y in 𝓝 x, radius (Θ y) = 1 →
      ∀ (L : E →L[ℝ] (ℝ × ℝ)), HasFDerivAt Θ L y → ∀ (v : E),
        HasDerivAt (fun t : ℝ => cf31NormalizedCircleSlope31 second (Θ (y + t • v)))
          (cf31CircleForm (Θ y) (L v) / (2 * Real.pi)) 0 := by
  have hor (second : Bool) (y : E) (hy : radius (Θ y) = 1)
      (hn : (if second then (Θ y).2 else (Θ y).1) ≠ 0)
      (L : E →L[ℝ] (ℝ × ℝ)) (hL : HasFDerivAt Θ L y) (v : E) :
      HasDerivAt (fun t : ℝ => cf31NormalizedCircleSlope31 second (Θ (y + t • v)))
        (cf31CircleForm (Θ y) (L v) / (2 * Real.pi)) 0 := by
    have hline : HasDerivAt (fun t : ℝ => y + t • v) v 0 :=
      (hasDerivAt_const_add_iff y).mpr (by
        simpa only [one_smul] using HasDerivAt.smul_const (hasDerivAt_id' (0 : ℝ)) v)
    have he : y + (0 : ℝ) • v = y := by rw [zero_smul, add_zero]
    have hf : HasDerivAt (fun t : ℝ => Θ (y + t • v)) (L v) 0 :=
      HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hL hline he.symm
    have hu : radius (Θ (y + (0 : ℝ) • v)) = 1 := by rw [he]; exact hy
    have hp : (if second then (Θ (y + (0 : ℝ) • v)).2 else (Θ (y + (0 : ℝ) • v)).1) ≠ 0 := by
      rw [he]
      exact hn
    simpa only [he] using cf31NormalizedCircleSlope_hasDerivAt31 second hf hu hp
  have ho : IsOpen {r : ℝ | r ≠ 0} :=
    isClosed_singleton.isOpen_compl
  by_cases h : (Θ x).1 ≠ 0
  · refine ⟨false, ?_⟩
    have hc : Filter.Tendsto (fun z : E => (Θ z).1) (𝓝 x) (𝓝 (Θ x).1) :=
      continuous_fst.continuousAt.comp hΘ
    have hn : ∀ᶠ z in 𝓝 x, (Θ z).1 ≠ 0 := hc.eventually (ho.mem_nhds h)
    filter_upwards [hn] with y hy
    intro hu L hL v
    exact hor false y hu (by simpa using hy) L hL v
  · have h0 : (Θ x).1 = 0 := not_ne_iff.mp h
    have h1 : (Θ x).2 ≠ 0 := by
      intro hz
      have e : (0 : ℝ) = 1 := by simpa only [radius, h0, hz, zero_mul, add_zero] using hx
      exact zero_ne_one e
    refine ⟨true, ?_⟩
    have hc : Filter.Tendsto (fun z : E => (Θ z).2) (𝓝 x) (𝓝 (Θ x).2) :=
      continuous_snd.continuousAt.comp hΘ
    have hn : ∀ᶠ z in 𝓝 x, (Θ z).2 ≠ 0 := hc.eventually (ho.mem_nhds h1)
    filter_upwards [hn] with y hy
    intro hu L hL v
    exact hor true y hu (by simpa using hy) L hL v

#print axioms cf31NormalizedCircleSlope_hasDerivAt31
#print axioms cf31NormalizedCircle_hasLocalPrimitive31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
end
