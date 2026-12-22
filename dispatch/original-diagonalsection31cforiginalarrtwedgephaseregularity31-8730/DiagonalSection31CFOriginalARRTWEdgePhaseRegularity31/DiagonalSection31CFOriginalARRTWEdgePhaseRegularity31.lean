import HigherReconstruction.DiagonalSection31CFOriginalARRTWEdgePhaseLocal31
import Mathlib.Tactic.Ring

/-! Exact original harmonic phase in the true all-subset product:
keep the directed direct/reflected pairs in their literal order,
and reflect only the second direction. Its radius is one before
any restriction to the strict chart. The same finite-coordinate
formula preserves any supplied ambient differentiability order. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

variable {b n : ℕ}

/-- Unit phase for the actual reported pair data on any product point,
including at a boundary chart value. -/
theorem cf31ARRTWOriginalEdgePhase_unit31 (G : Graph b n) (e : Slot b n)
    (w : (S : CF31ARRTWRetainedSubset31 b n) → CF31ARRTWEllipsoid (↥S.val)) :
    radius (cf31ARRTWEdgePhase31 G e w) = 1 := by
  let p := cf31DoublePhaseDirectPair G e
  let q := cf31DoublePhaseReflectedPair G e
  let d := cf31ARRTWPairDirection31 p (w (cf31ARRTWPairSubset31 p))
  let r := cf31ARRTWPairDirection31 q (w (cf31ARRTWPairSubset31 q))
  have hd : radius d = 1 := by
    change radius (cf31ARRTWPairDirection31 p (w (cf31ARRTWPairSubset31 p))) = 1
    rw [cf31ARRTWPairDirection_unit31]
    apply cf31UnitPhase_radius
    rw [cf31ARRTWPairGap_radius31]
    norm_num
  have hr : radius r = 1 := by
    change radius (cf31ARRTWPairDirection31 q (w (cf31ARRTWPairSubset31 q))) = 1
    rw [cf31ARRTWPairDirection_unit31]
    apply cf31UnitPhase_radius
    rw [cf31ARRTWPairGap_radius31]
    norm_num
  change radius (cf31PhaseMul d (bar r)) = 1
  have h : radius (cf31PhaseMul d (bar r)) = radius d * radius r := by
    change (d.1*r.1-d.2*(-r.2))*(d.1*r.1-d.2*(-r.2)) +
      (d.2*r.1+d.1*(-r.2))*(d.2*r.1+d.1*(-r.2)) =
        (d.1*d.1+d.2*d.2)*(r.1*r.1+r.2*r.2)
    ring
  exact h.trans (by rw [hd,hr,one_mul])

/-- Higher regularity of the identical phase formula on its four
existing coordinate functions; only the order, not the form, changes
from the C¹ A.8 chart. -/
theorem cf31ARRTWOriginalEdgePhase_contDiffOn31 {k : WithTop ℕ∞}
    (N : Set (Chart ℝ b n)) (A C : Bool → Chart ℝ b n → ℝ × ℝ)
    (hA : ∀ r, ContDiffOn ℝ k (A r) N) (hC : ∀ r, ContDiffOn ℝ k (C r) N) :
    ContDiffOn ℝ k (fun y => cf31PhaseMul (cf31ARRTWA8PairAmbientDirection31 A y)
      (bar (cf31ARRTWA8PairAmbientDirection31 C y))) N := by
  have hdir (V : Bool → Chart ℝ b n → ℝ × ℝ) (hV : ∀ r, ContDiffOn ℝ k (V r) N) :
      ContDiffOn ℝ k (cf31ARRTWA8PairAmbientDirection31 V) N := by
    have d := (hV false).sub (hV true)
    exact (d.fst.div_const _).prodMk (d.snd.div_const _)
  have a := hdir A hA
  have c := hdir C hC
  exact ((a.fst.mul c.fst).sub (a.snd.mul c.snd.neg)).prodMk
    ((a.snd.mul c.fst).add (a.fst.mul c.snd.neg))

#print axioms cf31ARRTWOriginalEdgePhase_unit31
#print axioms cf31ARRTWOriginalEdgePhase_contDiffOn31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
