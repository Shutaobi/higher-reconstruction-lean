import HigherReconstruction.DiagonalSection31CFOriginalARRTWNativeParentNormParameters31
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Explicit local coordinate half-chart of the *same* weighted
parent-center sphere. The controlling bilinear form uses the
original number of leaves of each child. It is not the ambient
sup norm; the chart center lies in the same linear mean/reflection
constraints, and its own weighted scalar product is the read.
The formulas do not divide by a boundary radius. -/
noncomputable section
open scoped BigOperators
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

variable {J : Type*} [Fintype J]

def cf31ARRTWCenterDot31 (m : J → ℕ) (x y : J → ℝ × ℝ) : ℝ :=
  ∑ j, (m j : ℝ) * ((x j).1 * (y j).1 + (x j).2 * (y j).2)

private theorem cf31ARRTWCenterDot_addL31 (m : J → ℕ) (x y z : J → ℝ × ℝ) :
    cf31ARRTWCenterDot31 m (x+y) z = cf31ARRTWCenterDot31 m x z + cf31ARRTWCenterDot31 m y z := by
  unfold cf31ARRTWCenterDot31
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  change (m j : ℝ)*(((x j).1+(y j).1)*(z j).1+((x j).2+(y j).2)*(z j).2) = _
  ring

private theorem cf31ARRTWCenterDot_comm31 (m : J → ℕ) (x y : J → ℝ × ℝ) :
    cf31ARRTWCenterDot31 m x y = cf31ARRTWCenterDot31 m y x := by
  unfold cf31ARRTWCenterDot31
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem cf31ARRTWCenterDot_smulL31 (m : J → ℕ) (u : ℝ) (x y : J → ℝ × ℝ) :
    cf31ARRTWCenterDot31 m (u • x) y = u * cf31ARRTWCenterDot31 m x y := by
  unfold cf31ARRTWCenterDot31
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  change (m j : ℝ)*((u*(x j).1)*(y j).1+(u*(x j).2)*(y j).2) = _
  ring

private theorem cf31ARRTWCenterDot_addR31 (m : J → ℕ) (x y z : J → ℝ × ℝ) :
    cf31ARRTWCenterDot31 m x (y+z) = cf31ARRTWCenterDot31 m x y + cf31ARRTWCenterDot31 m x z := by
  calc
    _ = cf31ARRTWCenterDot31 m (y+z) x := cf31ARRTWCenterDot_comm31 _ _ _
    _ = _ := by rw [cf31ARRTWCenterDot_addL31,cf31ARRTWCenterDot_comm31 m y x,cf31ARRTWCenterDot_comm31 m z x]

private theorem cf31ARRTWCenterDot_selfSmul31 (m : J → ℕ) (u : ℝ) (x : J → ℝ × ℝ) :
    cf31ARRTWCenterDot31 m (u • x) (u • x) = u^2 * cf31ARRTWCenterDot31 m x x := by
  rw [cf31ARRTWCenterDot_smulL31,cf31ARRTWCenterDot_comm31 m x (u • x),cf31ARRTWCenterDot_smulL31]
  ring

/-- The perpendicular chart coordinate at the same true parent-center vector. -/
def cf31ARRTWCenterOrthogonal31 (m : J → ℕ) (u x : J → ℝ × ℝ) : J → ℝ × ℝ :=
  x - cf31ARRTWCenterDot31 m x u • u

def cf31ARRTWCenterHemisphere31 (m : J → ℕ) (u v : J → ℝ × ℝ) : J → ℝ × ℝ :=
  v + Real.sqrt (1 - cf31ARRTWCenterDot31 m v v) • u

theorem cf31ARRTWCenterHemisphere_forward31 (m : J → ℕ) (u v : J → ℝ × ℝ)
    (hu : cf31ARRTWCenterDot31 m u u = 1) (hvu : cf31ARRTWCenterDot31 m v u = 0)
    (hv : cf31ARRTWCenterDot31 m v v < 1) :
    let x := cf31ARRTWCenterHemisphere31 m u v
    cf31ARRTWCenterDot31 m x x = 1 ∧ 0 < cf31ARRTWCenterDot31 m x u ∧
      cf31ARRTWCenterOrthogonal31 m u x = v := by
  intro x
  let a := Real.sqrt (1 - cf31ARRTWCenterDot31 m v v)
  have ha : 0 < a := Real.sqrt_pos.mpr (sub_pos.mpr hv)
  have hsq : a^2 = 1 - cf31ARRTWCenterDot31 m v v := Real.sq_sqrt (sub_nonneg.mpr hv.le)
  have da : cf31ARRTWCenterDot31 m x u = a := by
    change cf31ARRTWCenterDot31 m (v+a • u) u = a
    rw [cf31ARRTWCenterDot_addL31,cf31ARRTWCenterDot_smulL31,hu,hvu,mul_one,zero_add]
  refine ⟨?_,da.symm ▸ ha,?_⟩
  · change cf31ARRTWCenterDot31 m (v+a • u) (v+a • u) = 1
    have h₁ : cf31ARRTWCenterDot31 m (a • u) v = 0 := by
      rw [cf31ARRTWCenterDot_smulL31,cf31ARRTWCenterDot_comm31 m u v,hvu,mul_zero]
    have h₂ : cf31ARRTWCenterDot31 m v (a • u) = 0 :=
      (cf31ARRTWCenterDot_comm31 m v (a • u)).trans h₁
    rw [cf31ARRTWCenterDot_addL31,cf31ARRTWCenterDot_addR31 m v,
      cf31ARRTWCenterDot_addR31 m (a • u),h₁,h₂,
      cf31ARRTWCenterDot_selfSmul31,hu,hsq]
    ring
  · unfold cf31ARRTWCenterOrthogonal31
    rw [da]
    change v+a • u-a • u = v
    exact add_sub_cancel_right v (a • u)

theorem cf31ARRTWCenterHemisphere_inverse31 (m : J → ℕ) (u x : J → ℝ × ℝ)
    (hu : cf31ARRTWCenterDot31 m u u = 1) (hx : cf31ARRTWCenterDot31 m x x = 1)
    (ha : 0 < cf31ARRTWCenterDot31 m x u) :
    let v := cf31ARRTWCenterOrthogonal31 m u x
    cf31ARRTWCenterDot31 m v u = 0 ∧ cf31ARRTWCenterDot31 m v v < 1 ∧
      cf31ARRTWCenterHemisphere31 m u v = x := by
  intro v
  let a := cf31ARRTWCenterDot31 m x u
  have e : v + a • u = x := sub_add_cancel x (a • u)
  have hvu : cf31ARRTWCenterDot31 m v u = 0 := by
    have h : cf31ARRTWCenterDot31 m (v+a • u) u = a := congrArg (fun z => cf31ARRTWCenterDot31 m z u) e
    rw [cf31ARRTWCenterDot_addL31,cf31ARRTWCenterDot_smulL31,hu,mul_one] at h
    exact add_right_cancel (h.trans (zero_add a).symm)
  have h₁ : cf31ARRTWCenterDot31 m (a • u) v = 0 := by
    rw [cf31ARRTWCenterDot_smulL31,cf31ARRTWCenterDot_comm31 m u v,hvu,mul_zero]
  have h₂ : cf31ARRTWCenterDot31 m v (a • u) = 0 :=
    (cf31ARRTWCenterDot_comm31 m v (a • u)).trans h₁
  have h : cf31ARRTWCenterDot31 m (v+a • u) (v+a • u) = 1 := by rw [e,hx]
  rw [cf31ARRTWCenterDot_addL31,cf31ARRTWCenterDot_addR31 m v,
    cf31ARRTWCenterDot_addR31 m (a • u),h₁,h₂,cf31ARRTWCenterDot_selfSmul31,hu] at h
  have hsq : 1-cf31ARRTWCenterDot31 m v v = a^2 := by linarith only [h]
  refine ⟨hvu, by linarith only [hsq,sq_pos_of_ne_zero ha.ne'],?_⟩
  unfold cf31ARRTWCenterHemisphere31
  rw [hsq,Real.sqrt_sq ha.le]
  exact e

#print axioms cf31ARRTWCenterHemisphere_forward31
#print axioms cf31ARRTWCenterHemisphere_inverse31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
