import HigherReconstruction.DiagonalSection31CFOriginalARRTWEllipsoidClosureProject31
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Compactness.Compact
import Mathlib.Tactic.Linarith

/-! Compactness of the actual labelled moment-one factors and of the
same all-subset closure. This compactness is topological only: it
does not infer corner charts, orientability or a Stokes theorem. -/
noncomputable section
open scoped BigOperators Topology
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

theorem cf31ARRTWEllipsoid_compactSpace31 (J : Type*) [Fintype J] :
    CompactSpace (CF31ARRTWEllipsoid J) := by
  classical
  let A : Set (J → ℝ × ℝ) := {z | (∑ j, (z j).1) = 0 ∧ (∑ j, (z j).2) = 0 ∧
    (∑ j, ((z j).1^2 + (z j).2^2)) = 1}
  have f (j : J) : Continuous (fun z : J → ℝ × ℝ => (z j).1) :=
    continuous_fst.comp (continuous_apply j)
  have g (j : J) : Continuous (fun z : J → ℝ × ℝ => (z j).2) :=
    continuous_snd.comp (continuous_apply j)
  have m₁ : Continuous (fun z : J → ℝ × ℝ => ∑ j, (z j).1) :=
    continuous_finset_sum _ (fun j _ => f j)
  have m₂ : Continuous (fun z : J → ℝ × ℝ => ∑ j, (z j).2) :=
    continuous_finset_sum _ (fun j _ => g j)
  have m₃ : Continuous (fun z : J → ℝ × ℝ => ∑ j, ((z j).1^2 + (z j).2^2)) :=
    continuous_finset_sum _ (fun j _ => ((f j).pow 2).add ((g j).pow 2))
  have hA : IsClosed A :=
    (isClosed_eq m₁ continuous_const).inter ((isClosed_eq m₂ continuous_const).inter
      (isClosed_eq m₃ continuous_const))
  have hunit (a : ℝ) (h : a^2 ≤ 1) : |a| ≤ 1 := by
    apply abs_le.mpr
    constructor
    · by_contra! hb
      have hp := mul_pos (neg_pos.mpr (by linarith only [hb] : a+1 < 0))
        (neg_pos.mpr (by linarith only [hb] : a-1 < 0))
      nlinarith only [h,hp]
    · by_contra! hb
      have hp := mul_pos (by linarith only [hb] : 0 < a+1) (sub_pos.mpr hb)
      nlinarith only [h,hp]
  have hb : A ⊆ Metric.closedBall (0 : J → ℝ × ℝ) 1 := by
    intro z hz
    change (∑ j, (z j).1) = 0 ∧ (∑ j, (z j).2) = 0 ∧
      (∑ j, ((z j).1^2 + (z j).2^2)) = 1 at hz
    apply Metric.mem_closedBall.mpr
    rw [dist_zero_right]
    apply (pi_norm_le_iff_of_nonneg (show (0 : ℝ) ≤ 1 from zero_le_one)).mpr
    intro j
    have hbound : (z j).1^2 + (z j).2^2 ≤ 1 := by
      calc
        _ ≤ ∑ i : J, ((z i).1^2 + (z i).2^2) :=
          Finset.single_le_sum
            (fun i _ => add_nonneg (sq_nonneg (z i).1) (sq_nonneg (z i).2)) (Finset.mem_univ j)
        _ = 1 := hz.2.2
    apply norm_prod_le_iff.mpr
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    exact ⟨hunit _ (le_trans (le_add_of_nonneg_right (sq_nonneg (z j).2)) hbound),
      hunit _ (le_trans (le_add_of_nonneg_left (sq_nonneg (z j).1)) hbound)⟩
  exact isCompact_iff_compactSpace.mp ((isCompact_closedBall (0 : J → ℝ × ℝ) 1).of_isClosed_subset hA hb)

theorem cf31ARRTWOpenEllipsoidClosure_compactSpace31 (b n : ℕ) :
    CompactSpace (cf31ARRTWOpenEllipsoidClosure31 b n) := by
  letI (S : CF31ARRTWRetainedSubset31 b n) :
      CompactSpace (CF31ARRTWEllipsoid (↥S.val)) := cf31ARRTWEllipsoid_compactSpace31 _
  exact isCompact_iff_compactSpace.mp
    (isClosed_closure.isCompact :
      IsCompact (closure (Set.range (cf31ARRTWOpenEllipsoid31 (b := b) (m := n)))))

#print axioms cf31ARRTWEllipsoid_compactSpace31
#print axioms cf31ARRTWOpenEllipsoidClosure_compactSpace31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
