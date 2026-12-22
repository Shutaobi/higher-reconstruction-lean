import HigherReconstruction.DiagonalSection31CFOriginalCOneTwoTripleInwardPath31
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The literal ground-gauge scale of the invariant triple collar.
On the native half-ellipse, the actual corrected parent discriminant
is 3(1-r²). This yields a strictly positive radial derivative without
asserting any submersion of the full labelled forgetful map. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

def cf31COneTwoCollarQ31 (r : ℝ) : ℝ := Real.sqrt (3*(1-r^2))

def cf31COneTwoCollarOnEllipseD31 (s r u : ℝ) : ℝ :=
  (2/3:ℝ)*(-s*(r*u)+cf31COneTwoCollarQ31 r)

def cf31COneTwoCollarTau31 (s r u : ℝ) : ℝ :=
  r/cf31COneTwoCollarOnEllipseD31 s r u

theorem cf31COneTwoCollarOnEllipseD_read31 (s r u v : ℝ)
    (he : (2/3:ℝ)*u^2+2*v^2 = 1) :
    cf31COneTwoRadialRoot31 s (r*u) (r*v) = cf31COneTwoCollarOnEllipseD31 s r u := by
  have e : cf31COneTwoRadialRadicand31 (r*u) (r*v) = 3*(1-r^2) := by
    unfold cf31COneTwoRadialRadicand31
    linear_combination (-3*r^2) * he
  unfold cf31COneTwoRadialRoot31 cf31COneTwoCollarOnEllipseD31 cf31COneTwoCollarQ31
  rw [e]

private theorem cf31COneTwoCollarQ_pos31 {r : ℝ} (h : r^2 < 1) :
    0 < cf31COneTwoCollarQ31 r :=
  Real.sqrt_pos.mpr (mul_pos (by norm_num) (sub_pos.mpr h))

private theorem cf31COneTwoCollarQ_sq31 {r : ℝ} (h : r^2 < 1) :
    (cf31COneTwoCollarQ31 r)^2 = 3*(1-r^2) :=
  Real.sq_sqrt (mul_nonneg (by norm_num) (sub_nonneg.mpr h.le))

theorem cf31COneTwoCollarQ_hasDeriv31 (r : ℝ) (h : r^2 < 1) :
    HasDerivAt cf31COneTwoCollarQ31 (-3*r/cf31COneTwoCollarQ31 r) r := by
  let g (t : ℝ) := 3*(1-t^2)
  have hg : HasDerivAt g (-6*r) r := by
    have hx : HasDerivAt (fun t : ℝ => t*t) (2*r) r := by
      have H := (hasDerivAt_id r).mul (hasDerivAt_id r)
      change HasDerivAt (fun t : ℝ => t*t) (1*r+r*1) r at H
      rwa [show 1*r+r*1=2*r by ring] at H
    have H := HasDerivAt.const_mul (3:ℝ) (HasDerivAt.fun_sub (hasDerivAt_const r (1:ℝ)) hx)
    change HasDerivAt (fun t : ℝ => 3*(1-t*t)) (3*(0-2*r)) r at H
    rw [show (3:ℝ)*(0-2*r) = -6*r by ring] at H
    simpa only [g,pow_two] using H
  have hp : 0 < g r := mul_pos (by norm_num) (sub_pos.mpr h)
  have H := (Real.hasDerivAt_sqrt hp.ne').comp r hg
  let q := cf31COneTwoCollarQ31 r
  have hQ : q ≠ 0 := (cf31COneTwoCollarQ_pos31 h).ne'
  have e : (2*q)⁻¹*(-6*r) = -3*r/q := by
    field_simp [hQ]
    ring
  have H' : HasDerivAt cf31COneTwoCollarQ31 ((2*q)⁻¹*(-6*r)) r := by
    simpa only [Function.comp_def,one_div] using H
  rw [e] at H'
  exact H'

theorem cf31COneTwoCollarOnEllipseD_hasDeriv31 (s r u : ℝ) (h : r^2 < 1) :
    HasDerivAt (fun t => cf31COneTwoCollarOnEllipseD31 s t u)
      ((2/3:ℝ)*(-s*u-3*r/cf31COneTwoCollarQ31 r)) r := by
  have hlin : HasDerivAt (fun t : ℝ => -s*(t*u)) (-s*u) r := by
    have H := ((hasDerivAt_id r).mul_const u).const_mul (-s)
    simpa only [one_mul] using H
  have H := HasDerivAt.const_mul (2/3:ℝ)
    (HasDerivAt.fun_add hlin (cf31COneTwoCollarQ_hasDeriv31 r h))
  exact H.congr_deriv (by ring)

theorem cf31COneTwoCollarTau_hasDeriv31 (s r u : ℝ) (h : r^2 < 1)
    (hD : cf31COneTwoCollarOnEllipseD31 s r u ≠ 0) :
    HasDerivAt (fun t => cf31COneTwoCollarTau31 s t u)
      (2/(cf31COneTwoCollarQ31 r*(cf31COneTwoCollarOnEllipseD31 s r u)^2)) r := by
  let Q := cf31COneTwoCollarQ31 r
  let D := cf31COneTwoCollarOnEllipseD31 s r u
  let d := (2/3:ℝ)*(-s*u-3*r/Q)
  have hQ : Q ≠ 0 := (cf31COneTwoCollarQ_pos31 h).ne'
  have hQQ : Q^2 = 3*(1-r^2) := cf31COneTwoCollarQ_sq31 h
  have hE : D-r*d = 2/Q := by
    change (2/3:ℝ)*(-s*(r*u)+Q)-r*((2/3:ℝ)*(-s*u-3*r/Q)) = 2/Q
    field_simp [hQ]
    nlinarith only [hQQ]
  have hquot := (hasDerivAt_id r).div (cf31COneTwoCollarOnEllipseD_hasDeriv31 s r u h) hD
  change HasDerivAt (fun t => cf31COneTwoCollarTau31 s t u) ((1*D-r*d)/D^2) r at hquot
  have e : (1*D-r*d)/D^2 = 2/(Q*D^2) := by
    rw [one_mul,hE,div_div]
  rw [e] at hquot
  exact hquot

theorem cf31COneTwoCollarTau_deriv_pos31 (s r u : ℝ) (h : r^2 < 1)
    (hD : 0 < cf31COneTwoCollarOnEllipseD31 s r u) :
    0 < deriv (fun t => cf31COneTwoCollarTau31 s t u) r := by
  rw [(cf31COneTwoCollarTau_hasDeriv31 s r u h hD.ne').deriv]
  exact div_pos (by norm_num) (mul_pos (cf31COneTwoCollarQ_pos31 h) (pow_pos hD 2))

#print axioms cf31COneTwoCollarOnEllipseD_read31
#print axioms cf31COneTwoCollarQ_hasDeriv31
#print axioms cf31COneTwoCollarOnEllipseD_hasDeriv31
#print axioms cf31COneTwoCollarTau_hasDeriv31
#print axioms cf31COneTwoCollarTau_deriv_pos31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
