import HigherReconstruction.DiagonalSection31CFOriginalARRTWPairEllipsoidDirection31
import Batteries.Tactic.OpenPrivate
import Mathlib.Tactic.Linarith

/-! A two-label moment-one factor is determined by its ordered direction:
its two values are ±(direction / √2). The following actual open read
therefore identifies the factor coordinates, not only the harmonic
product. No topology or smoothness is used. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
open scoped BigOperators

variable {b n : ℕ}
open private cf31ARRTWPair_univ31
  from HigherReconstruction.DiagonalSection31CFOriginalARRTWPairEllipsoidDirection31

private theorem cf31ARRTWPair_add31 (p : CFDoubleOpenPair31 b n)
    (w : CF31ARRTWEllipsoid (↥(cf31ARRTWPairSubset31 p).val)) :
    w.val (cf31ARRTWPairFirst31 p) + w.val (cf31ARRTWPairSecond31 p) = 0 := by
  let i := cf31ARRTWPairFirst31 p
  let j := cf31ARRTWPairSecond31 p
  have hne : i ≠ j := by
    intro e
    have h : i.val = j.val := congrArg (fun a : ↥(cf31ARRTWPairSubset31 p).val => a.val) e
    exact p.property h
  have hu : (Finset.univ : Finset (↥(cf31ARRTWPairSubset31 p).val)) = {i,j} :=
    cf31ARRTWPair_univ31 p
  have sum_read (f : (↥(cf31ARRTWPairSubset31 p).val) → ℝ) :
      (∑ k, f k) = f i + f j := by
    rw [hu, Finset.sum_pair hne]
  apply Prod.ext
  · exact (sum_read (fun k => (w.val k).1)).symm.trans w.property.1
  · exact (sum_read (fun k => (w.val k).2)).symm.trans w.property.2.1

/-- Put the unit direction into the two actual ordered factor slots.
This formula is defined on all of ℝ² and is linear in that direction. -/
def cf31ARRTWPairPointOfDirection31 (second : Bool) (v : ℝ × ℝ) : ℝ × ℝ :=
  let s : ℝ := if second then -1 else 1
  (s * v.1 / Real.sqrt 2, s * v.2 / Real.sqrt 2)

theorem cf31ARRTWPairPointOfDirection_read31 (p : CFDoubleOpenPair31 b n)
    (w : CF31ARRTWEllipsoid (↥(cf31ARRTWPairSubset31 p).val)) :
    (∀ r : Bool, cf31ARRTWPairPointOfDirection31 r (cf31ARRTWPairDirection31 p w) =
      if r then w.val (cf31ARRTWPairSecond31 p) else w.val (cf31ARRTWPairFirst31 p)) := by
  let i := cf31ARRTWPairFirst31 p
  let j := cf31ARRTWPairSecond31 p
  let t : ℝ := Real.sqrt 2
  have ht2 : t^2 = 2 := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have e := cf31ARRTWPair_add31 p w
  have ex : (w.val i).1 + (w.val j).1 = 0 := congrArg (fun a : ℝ × ℝ => a.1) e
  have ey : (w.val i).2 + (w.val j).2 = 0 := congrArg (fun a : ℝ × ℝ => a.2) e
  have cancel (a : ℝ) : (a / t) / t = a / 2 := by
    have ht : t ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 2)).ne'
    have h2 : (((a/t)/t) * (2:ℝ)) = a := by
      calc
        (((a/t)/t) * (2:ℝ)) = ((a/t)/t) * (t*t) :=
          congrArg (fun x : ℝ => ((a/t)/t) * x) (ht2.symm.trans (pow_two t))
        _ = (((a/t)/t) * t) * t := (mul_assoc _ _ _).symm
        _ = (a/t) * t := congrArg (fun x : ℝ => x * t) (div_mul_cancel₀ (a/t) ht)
        _ = a := div_mul_cancel₀ a ht
    exact ((div_eq_iff (by norm_num : (2:ℝ) ≠ 0)).2 h2.symm).symm
  have h (a c : ℝ) (ea : a + c = 0) :
      (1 * ((a-c)/t))/t = a ∧ (-1 * ((a-c)/t))/t = c := by
    constructor
    · rw [one_mul, cancel]
      linarith
    · have e1 : (-1) * ((a-c)/t) = -((a-c)/t) := neg_one_mul _
      rw [e1, neg_div, cancel]
      linarith
  have h₁ := h _ _ ex
  have h₂ := h _ _ ey
  intro r
  cases r
  · exact Prod.ext h₁.1 h₂.1
  · exact Prod.ext h₁.2 h₂.2

theorem cf31ARRTWPairPointOfDirection_open31 (U : CFConfPlus31 ℝ b n)
    (p : CFDoubleOpenPair31 b n) (r : Bool) :
    let w := cf31ARRTWOpenEllipsoid31 U (cf31ARRTWPairSubset31 p)
    cf31ARRTWPairPointOfDirection31 r (cf31UnitPhase (cf31DoubleOpenGap U p)) =
      if r then w.val (cf31ARRTWPairSecond31 p) else w.val (cf31ARRTWPairFirst31 p) := by
  intro w
  rw [← cf31ARRTWOpenPairDirection31 U p]
  exact cf31ARRTWPairPointOfDirection_read31 p w r

#print axioms cf31ARRTWPairPointOfDirection_read31
#print axioms cf31ARRTWPairPointOfDirection_open31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
