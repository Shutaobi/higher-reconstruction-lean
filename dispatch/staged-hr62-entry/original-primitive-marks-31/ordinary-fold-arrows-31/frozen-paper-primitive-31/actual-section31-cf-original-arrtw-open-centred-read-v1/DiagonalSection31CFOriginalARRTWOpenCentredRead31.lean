import HigherReconstruction.DiagonalSection31CFOriginalARRTWOpenCentredGauge31
import HigherReconstruction.DiagonalSection31CFOriginalARRTWOpenCentredAmbient31

/-! Literal comparison of the published centered gauge on the existing
ordered open configuration with its already existing ambient affine
read. Equality here concerns the finite coordinates of the actual
representative, not an identification of compactifications. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
variable {b n : ℕ}

def cf31ARRTWOpenUnitAffine : CFPositiveAffine31 ℝ := ⟨(0,1), zero_lt_one⟩

def cf31ARRTWOpenSectionRaw (x : OpenChart ℝ b n) : CFConfPlus31 ℝ b n :=
  cf31ARRTWOpenCentred (cfRestoreAffine31 cf31ARRTWOpenUnitAffine x)

theorem cf31ARRTWOpenUnitDoubled_read31 (x : OpenChart ℝ b n) (p : CFDoubleLabels31 b n) :
    cf31DoubleOpenPoint (cfRestoreAffine31 cf31ARRTWOpenUnitAffine x) p =
      cf31ARRTWAmbientDoubledPoint x.val p := by
  have h (i : Fin (b+1)) :
      (cfRestoreAffine31 cf31ARRTWOpenUnitAffine x).air i = aerial x.val i := by
    apply Prod.ext
    · change (0:ℝ) + 1*(aerial x.val i).1 = (aerial x.val i).1
      rw [one_mul, zero_add]
    · change (1:ℝ)*(aerial x.val i).2 = (aerial x.val i).2
      exact one_mul _
  rcases p with i | p
  · exact h i
  · rcases p with i | j
    · exact congrArg bar (h i)
    · apply Prod.ext
      · change (0:ℝ) + 1*x.val (.inr j) = x.val (.inr j)
        rw [one_mul, zero_add]
      · rfl

private theorem cf31ARRTWOpenUnitMean_read31 (x : OpenChart ℝ b n) :
    cf31ARRTWOpenMean (cfRestoreAffine31 cf31ARRTWOpenUnitAffine x) =
      cf31ARRTWAmbientMean x.val := by
  unfold cf31ARRTWOpenMean cf31ARRTWAmbientMean
  simp only [cf31ARRTWOpenUnitDoubled_read31]

private theorem cf31ARRTWOpenUnitScale_read31 (x : OpenChart ℝ b n) :
    cf31ARRTWOpenScale (cfRestoreAffine31 cf31ARRTWOpenUnitAffine x) =
      cf31ARRTWAmbientScale x.val := by
  unfold cf31ARRTWOpenScale cf31ARRTWAmbientScale cf31ARRTWOpenSqMoment cf31ARRTWAmbientSqMoment
  simp only [cf31ARRTWOpenUnitDoubled_read31, cf31ARRTWOpenUnitMean_read31]

theorem cf31ARRTWOpenSectionRaw_normalize31 (x : OpenChart ℝ b n) :
    cfNormalizeAffine31 (cf31ARRTWOpenSectionRaw x) = x := by
  change cfNormalizeAffine31 (cf31ARRTWOpenCentred (cfRestoreAffine31 cf31ARRTWOpenUnitAffine x)) = x
  exact (cf31ARRTWOpenCentred_normalize31 _).trans
    (cfConfPositiveAffineNormalize_restore31 cf31ARRTWOpenUnitAffine x)

theorem cf31ARRTWOpenSectionRaw_ambient31 (x : OpenChart ℝ b n) :
    cf31A8AffineOutput (cf31ARRTWOpenSectionRaw x) = cf31ARRTWAmbientSection x.val := by
  let U := cfRestoreAffine31 cf31ARRTWOpenUnitAffine x
  let P : CFPositiveAffine31 ℝ :=
    ⟨(-(cf31ARRTWOpenScale U * cf31ARRTWOpenMean U), cf31ARRTWOpenScale U),
      inv_pos.mpr (Real.sqrt_pos.mpr (cf31ARRTWOpenSqMoment_pos31 U))⟩
  let Q : CFPositiveAffine31 ℝ :=
    ⟨(-(cf31ARRTWAmbientScale x.val * cf31ARRTWAmbientMean x.val), cf31ARRTWAmbientScale x.val),
      cf31ARRTWAmbientScale_pos31 x.val⟩
  have hP : P = Q := by
    apply Subtype.ext
    change (-(cf31ARRTWOpenScale U * cf31ARRTWOpenMean U), cf31ARRTWOpenScale U) =
      (-(cf31ARRTWAmbientScale x.val * cf31ARRTWAmbientMean x.val), cf31ARRTWAmbientScale x.val)
    rw [cf31ARRTWOpenUnitScale_read31 x, cf31ARRTWOpenUnitMean_read31 x]
  have hMul : cfConfPositiveAffineMul31 Q cf31ARRTWOpenUnitAffine = Q := by
    apply Subtype.ext
    apply Prod.ext
    · change Q.val.1 + Q.val.2 * (0:ℝ) = Q.val.1
      rw [mul_zero, add_zero]
    · change Q.val.2 * (1:ℝ) = Q.val.2
      exact mul_one _
  change cf31A8AffineOutput (cfConfPositiveAffineAct31 P U) = cf31ARRTWAmbientSection x.val
  rw [hP]
  change cf31A8AffineOutput (cfConfPositiveAffineAct31 Q (cfRestoreAffine31 cf31ARRTWOpenUnitAffine x)) =
    cf31A8RestoreAffineCoordinates (cf31A8AffineInput Q x)
  rw [cfConfPositiveAffineAct_restore31 Q cf31ARRTWOpenUnitAffine x, hMul]
  exact (cf31A8RestoreAffine_coordinates31 Q x).symm

theorem cf31ARRTWOpenSectionRaw_phase31 (G : Graph b n) (e : Slot b n) (x : OpenChart ℝ b n) :
    cf31ConfEdgePhase G e (cf31ARRTWOpenSectionRaw x) = cf31PrintedEdgePhase G x.val e := by
  rw [cf31ConfEdgePhase_normalized, cf31ARRTWOpenSectionRaw_normalize31]

#print axioms cf31ARRTWOpenUnitDoubled_read31
#print axioms cf31ARRTWOpenSectionRaw_normalize31
#print axioms cf31ARRTWOpenSectionRaw_ambient31
#print axioms cf31ARRTWOpenSectionRaw_phase31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
