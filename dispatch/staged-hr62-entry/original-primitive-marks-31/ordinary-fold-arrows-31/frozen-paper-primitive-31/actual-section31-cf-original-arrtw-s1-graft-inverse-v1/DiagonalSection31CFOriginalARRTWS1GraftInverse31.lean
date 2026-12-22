import HigherReconstruction.DiagonalSection31CFOriginalA5S1AerialPairCoordinates31
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Ring

/-! The actual inverse parameter change for one Type-I aerial pair.
The first-aerial gauge keeps the source a+i h as its affine frame;
the published center and child coordinate are recovered with no
division by the active radius, including at r=0. No atlas assumed. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

abbrev CF31ARRTWS1GraftFrame31 := (ℝ × ℝ) × (ℝ × (ℝ × ℝ))

def cf31ARRTWS1InverseCenter31 (t : CF31ARRTWS1GraftFrame31) : ℝ × ℝ :=
  (t.1.1 + t.1.2 * t.2.1 * t.2.2.1 / 2,
   t.1.2 + t.1.2 * t.2.1 * t.2.2.2 / 2)

def cf31ARRTWS1InverseRadius31 (t : CF31ARRTWS1GraftFrame31) : ℝ :=
  (t.1.2 / Real.sqrt 2) * t.2.1

def cf31ARRTWS1InverseShape31 (t : CF31ARRTWS1GraftFrame31) : ℝ × ℝ :=
  (t.2.2.1 / Real.sqrt 2, t.2.2.2 / Real.sqrt 2)

def cf31ARRTWS1AffineRestorePoint31 (a : ℝ × ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (a.1 + a.2*p.1, a.2*p.2)

private theorem cf31ARRTWS1Inverse_scale31 (h ρ a : ℝ) :
    ((h / Real.sqrt 2) * ρ) * (a / Real.sqrt 2) = h*ρ*a/2 := by
  let q := Real.sqrt (2:ℝ)
  have hq : q^2 = 2 := Real.sq_sqrt (by norm_num)
  change ((h/q)*ρ)*(a/q) = h*ρ*a/2
  calc
    _ = ((h/q)*(a/q))*ρ := by ring
    _ = (h*a/(q*q))*ρ := by rw [div_mul_div_comm]
    _ = (h*a/2)*ρ := by rw [← pow_two, hq]
    _ = _ := by ring

theorem cf31ARRTWS1Inverse_graftPair31 (t : CF31ARRTWS1GraftFrame31) :
    let a := t.1
    let ρ := t.2.1
    let u := t.2.2
    let ζ := cf31ARRTWS1InverseCenter31 t
    let r := cf31ARRTWS1InverseRadius31 t
    let v := cf31ARRTWS1InverseShape31 t
    ζ - r • v = a ∧ ζ + r • v = cf31ARRTWS1AffineRestorePoint31 a (ρ*u.1,1+ρ*u.2) := by
  intro a ρ u ζ r v
  have e₀ : r*v.1 = a.2*ρ*u.1/2 := cf31ARRTWS1Inverse_scale31 a.2 ρ u.1
  have e₁ : r*v.2 = a.2*ρ*u.2/2 := cf31ARRTWS1Inverse_scale31 a.2 ρ u.2
  constructor
  · apply Prod.ext
    · change a.1 + a.2*ρ*u.1/2 - r*v.1 = a.1
      rw [e₀]
      ring
    · change a.2 + a.2*ρ*u.2/2 - r*v.2 = a.2
      rw [e₁]
      ring
  · apply Prod.ext
    · change a.1 + a.2*ρ*u.1/2 + r*v.1 = a.1 + a.2*(ρ*u.1)
      rw [e₀]
      ring
    · change a.2 + a.2*ρ*u.2/2 + r*v.2 = a.2*(1+ρ*u.2)
      rw [e₁]
      ring

/-- The graft radius and its original native radius differ by a positive
factor even at the face. Its exact value is h/√2, not h, and the center
is not used in place of the source. -/
theorem cf31ARRTWS1Inverse_radius31 (t : CF31ARRTWS1GraftFrame31) (h : 0 < t.1.2) :
    0 < t.1.2 / Real.sqrt 2 ∧
    (cf31ARRTWS1InverseRadius31 t = 0 ↔ t.2.1 = 0) ∧
    (0 < cf31ARRTWS1InverseRadius31 t ↔ 0 < t.2.1) := by
  have hq : 0 < Real.sqrt (2:ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have a := div_pos h hq
  refine ⟨a,?_,?_⟩
  · change ((t.1.2 / Real.sqrt 2)*t.2.1 = 0 ↔ t.2.1 = 0)
    exact ⟨fun e => (mul_eq_zero.mp e).resolve_left a.ne',
      fun e => by rw [e,mul_zero]⟩
  · change (0 < (t.1.2 / Real.sqrt 2)*t.2.1 ↔ 0 < t.2.1)
    constructor
    · intro p
      by_contra! hn
      exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos a.le hn)) p
    · exact mul_pos a

/-- Recover the original ρ and u from these graft parameters without
division by the radial variable. Only the source height is inverted. -/
theorem cf31ARRTWS1Inverse_radiusShapeRead31 (t : CF31ARRTWS1GraftFrame31) (h : 0 < t.1.2) :
    let q := Real.sqrt (2:ℝ)
    q * cf31ARRTWS1InverseRadius31 t / t.1.2 = t.2.1 ∧
      q • cf31ARRTWS1InverseShape31 t = t.2.2 := by
  intro q
  have hq : q ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 2)).ne'
  have f (a : ℝ) : q*(a/q) = a := by
    rw [mul_comm q, div_mul_cancel₀ _ hq]
  constructor
  · change q*((t.1.2/q)*t.2.1)/t.1.2 = t.2.1
    calc
      _ = (t.2.1*t.1.2)/t.1.2 := by rw [← mul_assoc, f, mul_comm t.1.2]
      _ = _ := (div_eq_iff h.ne').2 rfl
  · apply Prod.ext
    · exact f t.2.2.1
    · exact f t.2.2.2

theorem cf31ARRTWS1Inverse_nativeMoving31 {b n : ℕ} (x : Chart ℝ b n)
    (t : CF31ARRTWS1GraftFrame31) :
    let Y := cf31A5S1PairChart x t.2.1 t.2.2
    cf31ARRTWS1InverseCenter31 t +
      cf31ARRTWS1InverseRadius31 t • cf31ARRTWS1InverseShape31 t =
        cf31ARRTWS1AffineRestorePoint31 t.1 (aerial Y (cf31A5S1PairMoving b)) ∧
      cf31A5S1PairForget Y = x := by
  intro Y
  exact ⟨(cf31ARRTWS1Inverse_graftPair31 t).2,
    cf31A5S1PairForget_chart31 x t.2.1 t.2.2⟩

#print axioms cf31ARRTWS1Inverse_graftPair31
#print axioms cf31ARRTWS1Inverse_nativeMoving31
#print axioms cf31ARRTWS1Inverse_radius31
#print axioms cf31ARRTWS1Inverse_radiusShapeRead31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
