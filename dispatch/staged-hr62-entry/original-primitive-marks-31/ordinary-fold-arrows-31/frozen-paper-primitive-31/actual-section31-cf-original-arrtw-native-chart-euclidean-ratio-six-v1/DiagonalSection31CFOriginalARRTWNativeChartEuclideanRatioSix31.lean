import HigherReconstruction.DiagonalSection31CFOriginalARRTWNativeChartRatioSix31
import HigherReconstruction.DiagonalSection31CFOriginalARRTWComplexModulus31
import Mathlib.Tactic.Abel

/-! Published ARRTW Eq. (6) on the exact original open doubled
coordinates, using the genuinely Euclidean complex modulus.
Reuse the same exact child and parent scale identity. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

variable {b n : ℕ}

/-- The exact canonical center-gap criterion used by Eq. (6),
with a genuinely separated sibling-center denominator. Both
invariants are read in the centered doubled open configuration. -/
theorem cf31ARRTWOriginalChartRatio6_euclideanOpen31 (U : CFConfPlus31 ℝ b n)
    (P B : CF31ARRTWRetainedSubset31 b n) (hBP : B.val ⊆ P.val)
    (C D : Finset (CFDoubleLabels31 b n)) (hC : C.Nonempty) (hD : D.Nonempty)
    (hCB : C ⊆ B.val) (hDP : D ⊆ P.val) :
    let w := cf31ARRTWOpenEllipsoid31 U
    let z := cf31DoubleOpenPoint (cf31ARRTWOpenCentred U)
    let a := cf31ARRTWChildCenterIn31 B C hCB w
    let d := cf31ARRTWChildCenterIn31 P D hDP w - cf31ARRTWChildCenterIn31 P B.val hBP w
    d ≠ 0 →
    cf31ARRTWComplexModulus31 (cf31ARRTWClusterCenter31 C z - cf31ARRTWClusterCenter31 B.val z) /
      cf31ARRTWComplexModulus31 (cf31ARRTWClusterCenter31 D z - cf31ARRTWClusterCenter31 B.val z) =
        cf31ARRTWActualChildScale31 P B hBP w * cf31ARRTWComplexModulus31 a / cf31ARRTWComplexModulus31 d := by
  intro w z a d hne
  let V := cf31ARRTWOpenCentred U
  let r := cf31ARRTWClusterRadius31 P.val z
  let s := cf31ARRTWClusterRadius31 B.val z
  let t := cf31ARRTWActualChildScale31 P B hBP w
  have hB : B.val.Nonempty := hC.mono hCB
  have hr : 0 < r := cf31ARRTWClusterRadius_pos31 P.val P.property z (cf31DoubleOpenPoint_injective V)
  have hs : 0 < s := cf31ARRTWClusterRadius_pos31 B.val B.property z (cf31DoubleOpenPoint_injective V)
  have eqScale : s = r*t := cf31ARRTWOriginalChildScale_openRatio31 U P B hBP
  have eqU : cf31ARRTWOpenEllipsoid31 V = w := by
    unfold V cf31ARRTWOpenCentred
    exact cf31ARRTWOpenEllipsoid_act31 _ U
  have h₁ := cf31ARRTWChildCenterIn_open31 V B C hC hCB
  have h₂ := cf31ARRTWChildCenterIn_open31 V P D hD hDP
  have h₃ := cf31ARRTWChildCenterIn_open31 V P B.val hB hBP
  change cf31ARRTWClusterCenter31 C z = cf31ARRTWClusterCenter31 B.val z +
    s • cf31ARRTWChildCenterIn31 B C hCB (cf31ARRTWOpenEllipsoid31 V) at h₁
  change cf31ARRTWClusterCenter31 D z = cf31ARRTWClusterCenter31 P.val z +
    r • cf31ARRTWChildCenterIn31 P D hDP (cf31ARRTWOpenEllipsoid31 V) at h₂
  change cf31ARRTWClusterCenter31 B.val z = cf31ARRTWClusterCenter31 P.val z +
    r • cf31ARRTWChildCenterIn31 P B.val hBP (cf31ARRTWOpenEllipsoid31 V) at h₃
  rw [eqU] at h₁ h₂ h₃
  have num : cf31ARRTWClusterCenter31 C z - cf31ARRTWClusterCenter31 B.val z = s • a := by
    rw [h₁]
    change (cf31ARRTWClusterCenter31 B.val z + s • a)-cf31ARRTWClusterCenter31 B.val z = _
    abel
  have den : cf31ARRTWClusterCenter31 D z - cf31ARRTWClusterCenter31 B.val z = r • d := by
    rw [h₂,h₃]
    dsimp only [d]
    rw [smul_sub]
    abel
  rw [num,den,cf31ARRTWComplexModulus_smul_nonneg31 s hs.le a,
    cf31ARRTWComplexModulus_smul_nonneg31 r hr.le d,eqScale,mul_assoc]
  exact mul_div_mul_left _ _ hr.ne'

#print axioms cf31ARRTWOriginalChartRatio6_euclideanOpen31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
