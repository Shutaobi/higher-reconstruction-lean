import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Explicit re-normalization of the actual native parent centers
after the child radii have been separated as independent inward
coordinates. The fixed integer multiplicity is the number of the
original leaves of each child, never one unless it is a singleton.
The equation is precisely the weighted one needed in the same
ARRTW parent chart; no new covariance or compact model. -/
noncomputable section
open scoped BigOperators
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

variable {J : Type*} [Fintype J]

def cf31ARRTWParentRadiusReserve31 (r : J → ℝ) : ℝ := 1-∑ j, (r j)^2

def cf31ARRTWRenormalizedChildCenters31 (p : J → ℝ × ℝ) (r : J → ℝ) :
    J → ℝ × ℝ := fun j => (Real.sqrt (cf31ARRTWParentRadiusReserve31 r))⁻¹ • p j

theorem cf31ARRTWParentCenters_renormalize31
    (m : J → ℕ) (p : J → ℝ × ℝ) (r : J → ℝ)
    (hR : 0 < cf31ARRTWParentRadiusReserve31 r)
    (h₁ : (∑ j, (m j : ℝ) * (p j).1) = 0)
    (h₂ : (∑ j, (m j : ℝ) * (p j).2) = 0)
    (hM : (∑ j, (m j : ℝ) * ((p j).1^2+(p j).2^2)) = cf31ARRTWParentRadiusReserve31 r) :
    let q := cf31ARRTWRenormalizedChildCenters31 p r
    (∑ j, (m j : ℝ) * (q j).1) = 0 ∧
    (∑ j, (m j : ℝ) * (q j).2) = 0 ∧
    (∑ j, (m j : ℝ) * ((q j).1^2+(q j).2^2)) = 1 ∧
    ∀ j, (Real.sqrt (cf31ARRTWParentRadiusReserve31 r)) • q j = p j := by
  intro q
  let M := cf31ARRTWParentRadiusReserve31 r
  let s := Real.sqrt M
  have hs : 0 < s := Real.sqrt_pos.mpr hR
  have hs' : s ^ 2 = M := Real.sq_sqrt hR.le
  refine ⟨?_,?_,?_,?_⟩
  · change (∑ j, (m j : ℝ) * (s⁻¹ * (p j).1)) = 0
    simp_rw [mul_left_comm _ (s⁻¹)]
    rw [← Finset.mul_sum,h₁,mul_zero]
  · change (∑ j, (m j : ℝ) * (s⁻¹ * (p j).2)) = 0
    simp_rw [mul_left_comm _ (s⁻¹)]
    rw [← Finset.mul_sum,h₂,mul_zero]
  · have hh : s⁻¹ ^ 2 * M = 1 := by
      rw [← hs',← mul_pow,inv_mul_cancel₀ hs.ne',one_pow]
    calc
      _ = ∑ j, s⁻¹ ^ 2 * ((m j : ℝ) * ((p j).1^2+(p j).2^2)) := by
        apply Finset.sum_congr rfl
        intro j _
        change (m j : ℝ) * ((s⁻¹*(p j).1)^2+(s⁻¹*(p j).2)^2) = _
        rw [mul_pow,mul_pow,← mul_add,mul_left_comm]
      _ = _ := by rw [← Finset.mul_sum,hM]; exact hh
  · intro j
    change s • (s⁻¹ • p j) = p j
    rw [smul_smul,mul_inv_cancel₀ hs.ne',one_smul]

theorem cf31ARRTWParentCenters_restore31
    (m : J → ℕ) (q : J → ℝ × ℝ) (r : J → ℝ)
    (hR : 0 < cf31ARRTWParentRadiusReserve31 r)
    (h₁ : (∑ j, (m j : ℝ) * (q j).1) = 0)
    (h₂ : (∑ j, (m j : ℝ) * (q j).2) = 0)
    (hM : (∑ j, (m j : ℝ) * ((q j).1^2+(q j).2^2)) = 1) :
    let s := Real.sqrt (cf31ARRTWParentRadiusReserve31 r)
    let p (j : J) := s • q j
    (∑ j, (m j : ℝ) * (p j).1) = 0 ∧
    (∑ j, (m j : ℝ) * (p j).2) = 0 ∧
    (∑ j, (m j : ℝ) * ((p j).1^2+(p j).2^2)) = cf31ARRTWParentRadiusReserve31 r ∧
    cf31ARRTWRenormalizedChildCenters31 p r = q := by
  intro s p
  have hs : 0 < s := Real.sqrt_pos.mpr hR
  have hs' : s^2 = cf31ARRTWParentRadiusReserve31 r := Real.sq_sqrt hR.le
  refine ⟨?_,?_,?_,?_⟩
  · change (∑ j, (m j : ℝ) * (s * (q j).1)) = 0
    simp_rw [mul_left_comm _ s]
    rw [← Finset.mul_sum,h₁,mul_zero]
  · change (∑ j, (m j : ℝ) * (s * (q j).2)) = 0
    simp_rw [mul_left_comm _ s]
    rw [← Finset.mul_sum,h₂,mul_zero]
  · calc
      _ = ∑ j, s^2 * ((m j : ℝ) * ((q j).1^2+(q j).2^2)) := by
        apply Finset.sum_congr rfl
        intro j _
        change (m j : ℝ) * ((s*(q j).1)^2+(s*(q j).2)^2) = _
        rw [mul_pow,mul_pow,← mul_add,mul_left_comm]
      _ = _ := by rw [← Finset.mul_sum,hM,mul_one,hs']
  · funext j
    change s⁻¹ • (s • q j) = q j
    rw [smul_smul,inv_mul_cancel₀ hs.ne',one_smul]

#print axioms cf31ARRTWParentCenters_renormalize31
#print axioms cf31ARRTWParentCenters_restore31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
