import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith

noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

def cf31COneTwoInteriorAngle31 (x : ℝ) : ℝ :=
  Real.pi/2 - Real.arctan (x / Real.sqrt (1-x^2))

theorem cf31COneTwoInteriorAngle_read31 (x : ℝ) (hl : -1 < x) (hu : x < 1) :
    cf31COneTwoInteriorAngle31 x = Real.arccos x := by
  let t := Real.arccos x
  have h₀ : 0 ≤ t := Real.arccos_nonneg x
  have hπ : t ≤ Real.pi := Real.arccos_le_pi x
  have hc : Real.cos t = x := Real.cos_arccos hl.le hu.le
  have hh : 0 < 1-x^2 := by
    have h := mul_pos (show 0 < 1-x by linarith only [hu]) (show 0 < 1+x by linarith only [hl])
    nlinarith only [h]
  have e : (Real.sin t)^2 = 1-x^2 := by
    have h := Real.sin_sq_add_cos_sq t
    rw [hc] at h
    linarith only [h]
  have hs : 0 ≤ Real.sin t := Real.sin_nonneg_of_nonneg_of_le_pi h₀ hπ
  have he : Real.sqrt (1-x^2) = Real.sin t := by rw [← e,Real.sqrt_sq hs]
  have hp : 0 < Real.sin t := by rw [← he]; exact Real.sqrt_pos.mpr hh
  have ht₀ : 0 < t := by
    by_contra! h
    have et : t = 0 := le_antisymm h h₀
    rw [et,Real.sin_zero] at hp
    exact (lt_irrefl _ hp)
  have htπ : t < Real.pi := by
    by_contra! h
    have et : t = Real.pi := le_antisymm hπ h
    rw [et,Real.sin_pi] at hp
    exact (lt_irrefl _ hp)
  have etan : Real.tan (Real.pi/2-t) = x/Real.sqrt (1-x^2) := by
    rw [Real.tan_eq_sin_div_cos,Real.sin_sub,Real.cos_sub,Real.sin_pi_div_two,
      Real.cos_pi_div_two,hc,he]
    simp only [one_mul,zero_mul,sub_zero,zero_add]
  unfold cf31COneTwoInteriorAngle31
  rw [← etan,Real.arctan_tan (by linarith only [htπ]) (by linarith only [ht₀])]
  linarith

theorem cf31COneTwoInteriorAngle_contDiffAt31 (x : ℝ) (hl : -1 < x) (hu : x < 1) :
    ContDiffAt ℝ ⊤ cf31COneTwoInteriorAngle31 x := by
  let N (x : ℝ) := 1-x^2
  let O : Set ℝ := {x | 0<N x}
  have hN : ContDiff ℝ ⊤ N := contDiff_const.sub (contDiff_id.pow 2)
  have ho : IsOpen O := isOpen_lt continuous_const hN.continuous
  have hp : x ∈ O := by
    change 0 < 1-x^2
    have h := mul_pos (show 0 < 1-x by linarith only [hu]) (show 0 < 1+x by linarith only [hl])
    nlinarith only [h]
  have hq : ContDiffAt ℝ ⊤ (fun z => Real.sqrt (N z)) x :=
    (hN.contDiffOn.sqrt (fun z hz => (show 0 < N z from hz).ne')).contDiffAt (ho.mem_nhds hp)
  have hs : ContDiffAt ℝ ⊤ (fun z => z/Real.sqrt (N z)) x :=
    contDiff_id.contDiffAt.div hq (Real.sqrt_pos.mpr hp).ne'
  exact contDiffAt_const.sub (Real.contDiff_arctan.contDiffAt.comp x hs)

#print axioms cf31COneTwoInteriorAngle_read31
#print axioms cf31COneTwoInteriorAngle_contDiffAt31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end