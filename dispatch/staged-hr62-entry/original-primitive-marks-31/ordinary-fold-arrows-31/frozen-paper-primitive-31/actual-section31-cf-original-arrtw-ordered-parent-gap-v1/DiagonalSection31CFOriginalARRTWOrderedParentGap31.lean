import HigherReconstruction.DiagonalSection31CFOriginalARRTWEdgePhaseContinuous31
import Batteries.Tactic.OpenPrivate

/-! A literal ordered pair in a retained factor of the original ARRTW
product. The parent remembers the original leaf labels (including
their multiplicities at a deeper corner), not just the distinct child
centers. The original ordered gap is recovered by the one positive
parent radius on the actual open configurations. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

open private cf31ARRTWOpenClusterToRaw31
  from HigherReconstruction.DiagonalSection31CFOriginalARRTWEllipsoidForget31
open private cf31ARRTWEllipsoid_evalContinuous31
  from HigherReconstruction.DiagonalSection31CFOriginalARRTWEdgePhaseContinuous31

variable {b n : ℕ}

/-- Source minus target in the original parent factor, with the same
ordered doubled labels as the corresponding two-label factor. -/
def cf31ARRTWOrderedParentGap31 (p : CFDoubleOpenPair31 b n)
    (B : CF31ARRTWRetainedSubset31 b n) (hi : p.val.1 ∈ B.val) (hj : p.val.2 ∈ B.val)
    (w : CF31ARRTWEllipsoidProduct31 b n) : ℝ × ℝ :=
  (w B).val ⟨p.val.1,hi⟩ - (w B).val ⟨p.val.2,hj⟩

theorem cf31ARRTWOrderedParentGap_continuous31 (p : CFDoubleOpenPair31 b n)
    (B : CF31ARRTWRetainedSubset31 b n) (hi : p.val.1 ∈ B.val) (hj : p.val.2 ∈ B.val) :
    Continuous (cf31ARRTWOrderedParentGap31 p B hi hj) :=
  (cf31ARRTWEllipsoid_evalContinuous31 B ⟨p.val.1,hi⟩).sub
    (cf31ARRTWEllipsoid_evalContinuous31 B ⟨p.val.2,hj⟩)

theorem cf31ARRTWOrderedParentGap_open31 (U : CFConfPlus31 ℝ b n)
    (p : CFDoubleOpenPair31 b n) (B : CF31ARRTWRetainedSubset31 b n)
    (hi : p.val.1 ∈ B.val) (hj : p.val.2 ∈ B.val) :
    let r := cf31ARRTWClusterRadius31 B.val (cf31DoubleOpenPoint U)
    0 < r ∧ cf31DoubleOpenGap U p =
      r • cf31ARRTWOrderedParentGap31 p B hi hj (cf31ARRTWOpenEllipsoid31 U) := by
  intro r
  let z := cf31DoubleOpenPoint U
  have hr : 0 < r :=
    cf31ARRTWClusterRadius_pos31 B.val B.property z (cf31DoubleOpenPoint_injective U)
  let i : ↥B.val := ⟨p.val.1,hi⟩
  let j : ↥B.val := ⟨p.val.2,hj⟩
  have hRead (a : ↥B.val) : (cf31ARRTWOpenEllipsoid31 U B).val a =
      r⁻¹ • (z a.val - cf31ARRTWClusterCenter31 B.val z) :=
    (cf31ARRTWOpenEllipsoid_at31 U B a).trans
      (cf31ARRTWOpenClusterToRaw31 U B.val ⟨a.val,a.property⟩ a.val)
  have e : cf31ARRTWOrderedParentGap31 p B hi hj (cf31ARRTWOpenEllipsoid31 U) =
      r⁻¹ • cf31DoubleOpenGap U p := by
    change (cf31ARRTWOpenEllipsoid31 U B).val i -
      (cf31ARRTWOpenEllipsoid31 U B).val j = _
    rw [hRead i,hRead j,← smul_sub]
    apply congrArg (fun d : ℝ × ℝ => r⁻¹ • d)
    change (z p.val.1 - cf31ARRTWClusterCenter31 B.val z) -
      (z p.val.2 - cf31ARRTWClusterCenter31 B.val z) = z p.val.1 - z p.val.2
    abel
  refine ⟨hr,?_⟩
  rw [e,smul_smul,mul_inv_cancel₀ hr.ne',one_smul]

#print axioms cf31ARRTWOrderedParentGap_continuous31
#print axioms cf31ARRTWOrderedParentGap_open31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
