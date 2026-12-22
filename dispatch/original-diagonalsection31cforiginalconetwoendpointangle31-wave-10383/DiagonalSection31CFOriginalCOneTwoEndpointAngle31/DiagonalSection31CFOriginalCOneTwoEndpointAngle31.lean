import HigherReconstruction.DiagonalSection31CFOriginalCOneTwoHalfEllipse31
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The actual interval coordinate of the original normalized triple
uses a smooth arctan lift near each sine endpoint; it is never proved
smooth by differentiating arccos at ±1. The two sign neighborhoods
are the exact neighborhoods used on a noncollapsing aerial-gap
overlap. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

def cf31COneTwoEndpointAngle31 (right : Bool) (d h : ℝ) : ℝ :=
  let K := Real.sqrt (3/2:ℝ)/Real.sqrt (1/2:ℝ)
  if right then Real.pi+Real.arctan (K*(h/d)) else Real.arctan (K*(h/d))

private theorem cf31COneTwoEndpointAngle_onEllipse31 (θ : ℝ) (hθ : θ ∈ cf31COneTwoAngleInterval31)
    (right : Bool)
    (hs : if right then cf31COneTwoCollarEllipseU31 θ < 0 else 0 < cf31COneTwoCollarEllipseU31 θ) :
    cf31COneTwoEndpointAngle31 right (cf31COneTwoCollarEllipseU31 θ)
      (cf31COneTwoCollarEllipseV31 θ) = θ := by
  let A := Real.sqrt (3/2:ℝ)
  let B := Real.sqrt (1/2:ℝ)
  have hA : 0 < A := Real.sqrt_pos.mpr (by norm_num)
  have hB : 0 < B := Real.sqrt_pos.mpr (by norm_num)
  have hθ₀ : 0 ≤ θ := hθ.1
  have hθ₁ : θ ≤ Real.pi := hθ.2
  have hπ : Real.pi/2 ∈ Set.Icc (0:ℝ) Real.pi :=
    ⟨by linarith only [Real.pi_pos],by linarith only [Real.pi_pos]⟩
  have pos_branch (hc : 0 < Real.cos θ) : θ < Real.pi/2 := by
    by_contra! h
    have e := Real.strictAntiOn_cos.antitoneOn hπ hθ h
    rw [Real.cos_pi_div_two] at e
    exact (not_lt_of_ge e) hc
  have neg_branch (hc : Real.cos θ < 0) : Real.pi/2 < θ := by
    by_contra! h
    have e := Real.strictAntiOn_cos.antitoneOn hθ hπ h
    rw [Real.cos_pi_div_two] at e
    exact (not_lt_of_ge e) hc
  have arg_read (hc : Real.cos θ ≠ 0) :
      (A/B)*((B*Real.sin θ)/(A*Real.cos θ)) = Real.tan θ := by
    rw [Real.tan_eq_sin_div_cos]
    field_simp [hA.ne',hB.ne',hc] <;> ring
  cases right
  · change 0 < A*Real.cos θ at hs
    have hc : 0 < Real.cos θ := by
      by_contra! he
      exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hA.le he)) hs
    have hL : -(Real.pi/2) < θ := by linarith only [Real.pi_pos,hθ₀]
    have hR := pos_branch hc
    change Real.arctan ((A/B)*((B*Real.sin θ)/(A*Real.cos θ))) = θ
    rw [arg_read hc.ne',Real.arctan_tan hL hR]
  · change A*Real.cos θ < 0 at hs
    have hc : Real.cos θ < 0 := by
      by_contra! h
      exact (not_lt_of_ge (mul_nonneg hA.le h)) hs
    have hL : -(Real.pi/2) < θ-Real.pi := by linarith only [neg_branch hc]
    have hR : θ-Real.pi < Real.pi/2 := by linarith only [hθ₁,Real.pi_pos]
    change Real.pi+Real.arctan ((A/B)*((B*Real.sin θ)/(A*Real.cos θ))) = θ
    have e : Real.tan θ = Real.tan (θ-Real.pi) := (Real.tan_sub_pi θ).symm
    rw [arg_read hc.ne',e,Real.arctan_tan hL hR]
    ring

theorem cf31COneTwoEndpointAngle_ellipseRead31 (right : Bool) (p : ℝ × ℝ)
    (hp : p ∈ cf31COneTwoClosedHalfEllipse31)
    (hs : if right then p.1<0 else 0<p.1) :
    cf31COneTwoEndpointAngle31 right p.1 p.2 = cf31COneTwoEllipseAngle31 p := by
  let θ := cf31COneTwoEllipseAngle31 p
  have e : cf31COneTwoAngleEllipse31 θ = p := cf31COneTwoEllipseAngle_right31 p hp
  have eu : cf31COneTwoCollarEllipseU31 θ = p.1 := congrArg Prod.fst e
  have ev : cf31COneTwoCollarEllipseV31 θ = p.2 := congrArg Prod.snd e
  have hθ := cf31COneTwoEllipseAngle_mem31 p
  calc
    _ = cf31COneTwoEndpointAngle31 right (cf31COneTwoCollarEllipseU31 θ)
        (cf31COneTwoCollarEllipseV31 θ) := (congrArg₂ (cf31COneTwoEndpointAngle31 right) eu ev).symm
    _ = _ := cf31COneTwoEndpointAngle_onEllipse31 θ hθ right (by rw [eu]; exact hs)

theorem cf31COneTwoEndpointAngle_contDiffAt31 (right : Bool) (p : ℝ × ℝ)
    (hp : p.1 ≠ 0) :
    ContDiffAt ℝ ⊤ (fun z : ℝ × ℝ => cf31COneTwoEndpointAngle31 right z.1 z.2) p := by
  let K := Real.sqrt (3/2:ℝ)/Real.sqrt (1/2:ℝ)
  have hX : ContDiff ℝ ⊤ (fun z : ℝ × ℝ => z.1) := contDiff_fst
  have hH : ContDiff ℝ ⊤ (fun z : ℝ × ℝ => z.2) := contDiff_snd
  have hq : ContDiffAt ℝ ⊤ (fun z : ℝ × ℝ => K*(z.2/z.1)) p :=
    contDiff_const.contDiffAt.mul (hH.contDiffAt.div hX.contDiffAt hp)
  have h : ContDiffAt ℝ ⊤ (fun z : ℝ × ℝ => Real.arctan (K*(z.2/z.1))) p :=
    Real.contDiff_arctan.contDiffAt.comp p hq
  cases right
  · exact h
  · exact contDiff_const.contDiffAt.add h

#print axioms cf31COneTwoEndpointAngle_ellipseRead31
#print axioms cf31COneTwoEndpointAngle_contDiffAt31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
