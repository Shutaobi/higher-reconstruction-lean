import HigherReconstruction.HRMarkedCFActualGroundRankRelative31
import Mathlib.Data.Real.Basic

/-! Original two-ground outer coordinates are geometric even before
any edge/degree qualification of the face. For an actual real
cluster with exactly one outside old ground label, evaluate the
frozen ordered rank selectors in the standard (0,1) outer gauge.
There is no clean-graph assumption, and no replacement of the old
outside order by a choice of sign. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration

variable {b m : ℕ} {G : Codim b m} (F : RealFace G)

theorem cf31A5OriginalTwoGround_exactRanks31 (hTwo : m-F.grounds.card+1 = 2)
    (j : {j : Fin m // j ∉ F.grounds}) :
    F.before < 2 ∧ (cfRealExactGroundOutside31 F j).val < 2 ∧
      (cfRealExactGroundOutside31 F j).val ≠ (cfRealExactGroundMark31 F).val := by
  have hm : (cfRealExactGroundMark31 F).val < 2 :=
    lt_of_lt_of_le (cfRealExactGroundMark31 F).isLt hTwo.le
  have hj : (cfRealExactGroundOutside31 F j).val < 2 :=
    lt_of_lt_of_le (cfRealExactGroundOutside31 F j).isLt hTwo.le
  rw [cfRealExactGroundMark_rank31] at hm ⊢
  exact ⟨hm,hj,(cfRealExactGroundOutside_rank31 F j).1⟩

theorem cf31A5OriginalTwoGround_signedGap31 (hTwo : m-F.grounds.card+1 = 2)
    (j : {j : Fin m // j ∉ F.grounds}) :
    ((cfRealExactGroundOutside31 F j).val : ℝ) -
      ((cfRealExactGroundMark31 F).val : ℝ) = (-1:ℝ)^F.before := by
  let i := cfRealExactGroundOutside31 F j
  obtain ⟨hm,hi,hne⟩ := cf31A5OriginalTwoGround_exactRanks31 F hTwo j
  rw [cfRealExactGroundMark_rank31] at hne ⊢
  have h : F.before = 0 ∨ F.before = 1 := by omega
  rcases h with h | h
  · have e : i.val = 1 := by
      change i.val < 2 at hi
      change i.val ≠ F.before at hne
      omega
    change (i.val : ℝ) - (F.before : ℝ) = _
    simp [e,h]
  · have e : i.val = 0 := by
      change i.val < 2 at hi
      change i.val ≠ F.before at hne
      omega
    change (i.val : ℝ) - (F.before : ℝ) = _
    simp [e,h]

#print axioms cf31A5OriginalTwoGround_exactRanks31
#print axioms cf31A5OriginalTwoGround_signedGap31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
end
