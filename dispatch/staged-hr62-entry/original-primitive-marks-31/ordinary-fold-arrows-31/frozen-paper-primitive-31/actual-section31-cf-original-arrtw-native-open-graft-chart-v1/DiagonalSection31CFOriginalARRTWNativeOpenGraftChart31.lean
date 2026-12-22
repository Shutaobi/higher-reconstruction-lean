import HigherReconstruction.DiagonalSection31CFOriginalARRTWOpenDoubleReadConfig31
import HigherReconstruction.DiagonalSection31CFOriginalA8AffineOpenSmoothInverse31

/-! The original printed first-aerial coordinates are a smooth
function of the actual strict ARRTW doubled graft, with its labels
unchanged. The denominator is the first upper height, positive
on each strictly inward point (not necessarily at a boundary).
No extension of the blowdown is asserted where that height vanishes. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

variable {b n : ℕ}

def cf31ARRTWDoubleToAffineFrame31
    (z : CFDoubleLabels31 b n → ℝ × ℝ) : CF31A8AffineFrame b n
  | .inl false => (z (.inl 0)).1
  | .inl true => (z (.inl 0)).2
  | .inr (.inl (i, false)) => (z (.inl i.succ)).1
  | .inr (.inl (i, true)) => (z (.inl i.succ)).2
  | .inr (.inr j) => (z (.inr (.inr j))).1

def cf31ARRTWDoubleToNativeChart31 (z : CFDoubleLabels31 b n → ℝ × ℝ) : Chart ℝ b n :=
  fun i => cf31A8ReadAffineCoordinates (cf31ARRTWDoubleToAffineFrame31 z) (.inr i)

theorem cf31ARRTWDoubleToNativeChart_read31 (z : CF31ARRTWOriginalOpenDouble31 b n) :
    cf31ARRTWDoubleToNativeChart31 z.val =
      (cfNormalizeAffine31 (cf31ARRTWOriginalOpenDouble_toConfig31 z)).val := by
  have h : cf31ARRTWDoubleToAffineFrame31 z.val =
      cf31A8AffineOutput (cf31ARRTWOriginalOpenDouble_toConfig31 z) := by
    funext j
    rcases j with j | j
    · cases j <;> rfl
    · rcases j with ⟨i,u⟩ | j
      · cases u <;> rfl
      · rfl
  funext i
  change cf31A8ReadAffineCoordinates (cf31ARRTWDoubleToAffineFrame31 z.val) (.inr i) = _
  rw [h,cf31A8ReadAffine_coordinates31]
  rfl

theorem cf31ARRTWDoubleToNativeChart_contDiffAt31 {k : WithTop ℕ∞}
    (z : Chart ℝ b n → CFDoubleLabels31 b n → ℝ × ℝ) (y : Chart ℝ b n)
    (h : ∀ j, ContDiffAt ℝ k (fun x => z x j) y)
    (hpos : 0 < (z y (.inl 0)).2) :
    ContDiffAt ℝ k (fun x => cf31ARRTWDoubleToNativeChart31 (z x)) y := by
  let F : Chart ℝ b n → CF31A8AffineFrame b n :=
    fun x => cf31ARRTWDoubleToAffineFrame31 (z x)
  have hF : ContDiffAt ℝ k F y := by
    apply contDiffAt_pi.2
    intro j
    rcases j with j | j
    · cases j
      · exact (h (.inl 0)).fst
      · exact (h (.inl 0)).snd
    · rcases j with ⟨i,u⟩ | j
      · cases u
        · exact (h (.inl i.succ)).fst
        · exact (h (.inl i.succ)).snd
      · exact (h (.inr (.inr j))).fst
  have hR : ContDiffAt ℝ k (fun x => cf31A8ReadAffineCoordinates (F x)) y :=
    ((cf31A8ReadAffine_contDiffAt31 (F y) hpos).of_le le_top).fun_comp y hF
  apply contDiffAt_pi.2
  intro i
  exact contDiffAt_pi.1 hR (.inr i)

#print axioms cf31ARRTWDoubleToNativeChart_read31
#print axioms cf31ARRTWDoubleToNativeChart_contDiffAt31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
