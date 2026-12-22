import HigherReconstruction.DiagonalSection31CFOriginalARRTWRetainedChildOpenRead31
import Mathlib.Tactic.Abel

/-! Exact ancestry scale times child gap equals parent gap in all
actual canonical configurations, including when the intervening
radial parameter is zero. Both gaps use the same two original
retained labels. Extension uses only equality on the actual
ordered open configurations and continuity; no division at zero. -/
noncomputable section
open scoped BigOperators
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

variable {b n : ℕ}

def cf31ARRTWActualChildScale31 (B S : CF31ARRTWRetainedSubset31 b n)
    (hSB : S.val ⊆ B.val) (w : CF31ARRTWEllipsoidProduct31 b n) : ℝ :=
  cf31ARRTWClusterRadius31 Finset.univ (cf31ARRTWActualChildInParent31 B S hSB w)

private theorem cf31ARRTWActualChildGapFromShape31 {J : Type*} (S : Finset J)
    (p : J → ℝ × ℝ) (i j : J) (h : 0 < cf31ARRTWClusterRadius31 S p) :
    p i-p j = cf31ARRTWClusterRadius31 S p •
      (cf31ARRTWClusterShape31 S p i - cf31ARRTWClusterShape31 S p j) := by
  let r := cf31ARRTWClusterRadius31 S p
  let c := cf31ARRTWClusterCenter31 S p
  change p i-p j = r • (r⁻¹ • (p i-c) - r⁻¹ • (p j-c))
  rw [← smul_sub,smul_smul,mul_inv_cancel₀ h.ne',one_smul]
  abel

private theorem cf31ARRTWActualChildOpenScale_pos31 (B S : CF31ARRTWRetainedSubset31 b n)
    (hSB : S.val ⊆ B.val) (U : CFConfPlus31 ℝ b n) :
    0 < cf31ARRTWActualChildScale31 B S hSB (cf31ARRTWOpenEllipsoid31 U) := by
  let z := cf31DoubleOpenPoint (cf31ARRTWOpenCentred U)
  let r := cf31ARRTWClusterRadius31 B.val z
  let a := cf31ARRTWClusterCenter31 B.val z
  have hr : 0 < r := cf31ARRTWClusterRadius_pos31 B.val B.property z (cf31DoubleOpenPoint_injective _)
  have hJ : 1 < (Finset.univ : Finset (↥S.val)).card := by
    rw [Finset.card_univ,Fintype.card_coe]
    exact S.property
  apply cf31ARRTWClusterRadius_pos31 Finset.univ hJ
  intro i j h
  apply Subtype.ext
  apply cf31DoubleOpenPoint_injective (cf31ARRTWOpenCentred U)
  have read (i : ↥S.val) : cf31ARRTWActualChildInParent31 B S hSB (cf31ARRTWOpenEllipsoid31 U) i =
      r⁻¹ • (z i.val-a) := cf31ARRTWOpenEllipsoid_at31 U B ⟨i.val,hSB i.property⟩
  have H : r⁻¹ • (z i.val-a) = r⁻¹ • (z j.val-a) := (read i).symm.trans (h.trans (read j))
  have e := congrArg (fun q : ℝ × ℝ => r • q) H
  have e' : (r*r⁻¹) • (z i.val-a) = (r*r⁻¹) • (z j.val-a) := by
    simpa only [smul_smul] using e
  simp only [mul_inv_cancel₀ hr.ne',one_smul] at e'
  calc
    z i.val = (z i.val-a)+a := (sub_add_cancel _ _).symm
    _ = (z j.val-a)+a := congrArg (fun p : ℝ × ℝ => p+a) e'
    _ = z j.val := sub_add_cancel _ _

theorem cf31ARRTWActualChildGap_open31 (B S : CF31ARRTWRetainedSubset31 b n)
    (hSB : S.val ⊆ B.val) (i j : ↥S.val) (U : CFConfPlus31 ℝ b n) :
    let w := cf31ARRTWOpenEllipsoid31 U
    cf31ARRTWActualChildInParent31 B S hSB w i - cf31ARRTWActualChildInParent31 B S hSB w j =
      cf31ARRTWActualChildScale31 B S hSB w • ((w S).val i-(w S).val j) := by
  intro w
  have h := cf31ARRTWActualChildGapFromShape31 Finset.univ (cf31ARRTWActualChildInParent31 B S hSB w) i j
    (cf31ARRTWActualChildOpenScale_pos31 B S hSB U)
  rw [cf31ARRTWActualChildInParent_openRead31 U B S hSB i,
    cf31ARRTWActualChildInParent_openRead31 U B S hSB j] at h
  exact h

#print axioms cf31ARRTWActualChildGap_open31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
