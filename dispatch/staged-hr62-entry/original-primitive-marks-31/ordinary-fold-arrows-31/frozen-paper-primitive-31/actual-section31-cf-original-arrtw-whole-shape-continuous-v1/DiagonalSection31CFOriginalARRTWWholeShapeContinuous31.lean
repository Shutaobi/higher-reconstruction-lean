import HigherReconstruction.DiagonalSection31CFOriginalARRTWWholeTupleStrict31
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Positive-radius normalization of the same fixed retained subset
is continuous on the actual strict whole-factor locus. No regularity
of the ambient closure at a collision is asserted. -/
noncomputable section
open scoped BigOperators
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

variable {b n : ℕ}

theorem cf31ARRTWStrictWhole_shapeContinuous31
    (S : CF31ARRTWRetainedSubset31 b n) (j : ↥S.val) :
    ContinuousOn (fun w : CF31ARRTWEllipsoidProduct31 b n =>
      cf31ARRTWClusterShape31 S.val (cf31ARRTWWholeTuple31 w) j.val)
      (cf31ARRTWStrictWhole31 b n) := by
  let X := CF31ARRTWEllipsoidProduct31 b n
  let z : X → CFDoubleLabels31 b n → ℝ × ℝ := cf31ARRTWWholeTuple31
  let a (w : X) := cf31ARRTWClusterCenter31 S.val (z w)
  have ha₁ : Continuous (fun w : X => (a w).1) :=
    (continuous_finset_sum S.val (fun i _ => (cf31ARRTWWholeTuple_continuous31 i).fst)).div_const
      (S.val.card : ℝ)
  have ha₂ : Continuous (fun w : X => (a w).2) :=
    (continuous_finset_sum S.val (fun i _ => (cf31ARRTWWholeTuple_continuous31 i).snd)).div_const
      (S.val.card : ℝ)
  have ha : Continuous a := ha₁.prodMk ha₂
  let d (w : X) (i : CFDoubleLabels31 b n) := z w i - a w
  have hd (i : CFDoubleLabels31 b n) : Continuous (fun w : X => d w i) :=
    (cf31ARRTWWholeTuple_continuous31 i).sub ha
  have hr : Continuous (fun w : X => cf31ARRTWClusterRadius31 S.val (z w)) :=
    Real.continuous_sqrt.comp (continuous_finset_sum S.val (fun i _ =>
      ((hd i).fst.pow 2).add ((hd i).snd.pow 2)))
  have hn (w : X) (hw : w ∈ cf31ARRTWStrictWhole31 b n) :
      cf31ARRTWClusterRadius31 S.val (z w) ≠ 0 :=
    (cf31ARRTWClusterRadius_pos31 S.val S.property (z w) hw.2.1).ne'
  have e : (fun w : X => cf31ARRTWClusterShape31 S.val (z w) j.val) =
      fun w => ((d w j.val).1 / cf31ARRTWClusterRadius31 S.val (z w),
        (d w j.val).2 / cf31ARRTWClusterRadius31 S.val (z w)) := by
    funext w
    apply Prod.ext
    · change (cf31ARRTWClusterRadius31 S.val (z w))⁻¹ * (d w j.val).1 = _
      rw [div_eq_mul_inv,mul_comm]
    · change (cf31ARRTWClusterRadius31 S.val (z w))⁻¹ * (d w j.val).2 = _
      rw [div_eq_mul_inv,mul_comm]
  rw [e]
  exact (((hd j.val).fst.continuousOn).div hr.continuousOn hn).prodMk
    (((hd j.val).snd.continuousOn).div hr.continuousOn hn)

#print axioms cf31ARRTWStrictWhole_shapeContinuous31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
