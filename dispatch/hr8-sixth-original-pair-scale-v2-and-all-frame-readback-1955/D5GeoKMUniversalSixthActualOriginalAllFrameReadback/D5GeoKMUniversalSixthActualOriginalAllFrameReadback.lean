import D5GeoKMUniversalSixthActualOriginalPairScaling
import D5GeoKMUniversalOriginalVFrameCutCover
import D5GeoKMUniversalSixthActualAlternateFrameClosure

/-! The four original ratios on the sixth common open in every literal
original v frame, not just at a chosen pivot. In any of the sixteen
frames the entire ambient old v polynomial evaluation has the same base
and the same four generators as the sixth graph restricted in that
frame. The result is on the genuine named common open and does not assert
unproved global scheme coverage or commute closure with base change. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth

open W4Universal UniversalResidual
universe u

def actualSixthRelativeFrameFlip (frame : Fin 4 → Bool) (j : Fin 4) : Bool :=
  decide (frame j ≠ actualSixthStandardFrame j)

variable (K : Type u) [Field K] [CharZero K]

private theorem actualSixthOldPair_original_standard_mul (j : Fin 4) :
    actualOriginalVFrameVar K actualSixthStandardFrame j * actualSixthOldPairDenominator K j =
      actualSixthOldPairNumerator K j := by
  by_cases hj : j.val = 3
  · have hf : actualSixthStandardFrame j = true := by simp [actualSixthStandardFrame, hj]
    rw [actualOriginalVFrameVar, if_pos hf, actualSixthOldPairDenominator, if_pos hj,
      actualSixthOldPairNumerator, if_pos hj, actualSixthOldPairTail, mul_assoc]
    have h : gInvY K * gY K = 1 := (mul_comm _ _).trans (universal_w4_old_dense_y_unit K)
    rw [h, mul_one]
  · have hf : actualSixthStandardFrame j ≠ true := by simp [actualSixthStandardFrame, hj]
    rw [actualOriginalVFrameVar, if_neg hf, actualSixthOldPairDenominator, if_neg hj,
      actualSixthOldPairNumerator, if_neg hj, actualSixthOldPairTail, mul_assoc]
    have h : oldInvSuffix K j.castSucc * gCoeff K (suffixAt K j.castSucc) = 1 :=
      (mul_comm _ _).trans (oldSuffixMulInv K j.castSucc)
    rw [h, mul_one]

theorem actualSixthOriginalStandardFrame_read (j : Fin 4) :
    universalOldVDenseToSixth K (actualOriginalVFrameVar K actualSixthStandardFrame j) =
      oldUPrincipalVRead K (universalSixthGraphRatio K j) := by
  let f := universalOldVDenseToSixth K
  let d := f (actualSixthOldPairDenominator K j)
  let n := f (actualSixthOldPairNumerator K j)
  have hd : IsUnit d := by
    change IsUnit (universalOldVDenseToSixth K (actualSixthOldPairDenominator K j))
    rw [actualSixthOldPairDenominator_scaled]
    exact (actualSixthOldPairScale_unit K j).mul
      (IsUnit.map (oldUPrincipalVRead K) (universalSixthGraphDenominator_isUnit K j))
  have hOld : f (actualOriginalVFrameVar K actualSixthStandardFrame j) * d = n := by
    change f (actualOriginalVFrameVar K actualSixthStandardFrame j) *
      f (actualSixthOldPairDenominator K j) = f (actualSixthOldPairNumerator K j)
    rw [← map_mul, actualSixthOldPair_original_standard_mul]
  exact hd.mul_right_cancel (hOld.trans (actualSixthOldPair_ratio_mul_denominator K j).symm)

private theorem actualSixthOldFrame_changed_ratio (frame : Fin 4 → Bool) (j : Fin 4)
    (hj : frame j ≠ actualSixthStandardFrame j) :
    actualOriginalVFrameVar K actualSixthStandardFrame j * actualOriginalVFrameVar K frame j = 1 := by
  have hp : (gY K * oldInvSuffix K j.castSucc) * (actualSixthOldPairTail K j * gInvY K) = 1 := by
    rw [actualSixthOldPairTail]
    calc
      _ = (gY K * gInvY K) * (gCoeff K (suffixAt K j.castSucc) * oldInvSuffix K j.castSucc) := by
        ac_rfl
      _ = _ := by rw [universal_w4_old_dense_y_unit, oldSuffixMulInv, one_mul]
  rw [actualSixthOldPairTail] at hp
  by_cases hs : actualSixthStandardFrame j = true
  · have hf : frame j ≠ true := fun h => hj (h.trans hs.symm)
    simpa only [actualOriginalVFrameVar, if_pos hs, if_neg hf] using (mul_comm _ _).trans hp
  · have hs' : actualSixthStandardFrame j = false := Bool.eq_false_iff.mpr hs
    have hf : frame j = true := Bool.ne_false_iff.mp (fun h => hj (h.trans hs'.symm))
    simpa only [actualOriginalVFrameVar, if_neg hs, if_pos hf] using hp

theorem actualSixthOriginalFrame_read_X (frame : Fin 4 → Bool) (j : Fin 4) :
    universalOldVDenseToSixth K (actualOriginalVFrameVar K frame j) =
      sixthActualAlternateDenseVar K (actualSixthRelativeFrameFlip frame) j := by
  by_cases hj : frame j = actualSixthStandardFrame j
  · have hf : actualSixthRelativeFrameFlip frame j ≠ true := by
      simp [actualSixthRelativeFrameFlip, hj]
    have he : actualOriginalVFrameVar K frame j = actualOriginalVFrameVar K actualSixthStandardFrame j := by
      simp only [actualOriginalVFrameVar, hj]
    rw [sixthActualAlternateDenseVar, if_neg hf, he, actualSixthOriginalStandardFrame_read]
  · have hf : actualSixthRelativeFrameFlip frame j = true := by
      simp [actualSixthRelativeFrameFlip, hj]
    rw [sixthActualAlternateDenseVar, if_pos hf]
    let g := universalOldVDenseToSixth K
    let γ := oldUPrincipalVRead K (universalSixthGraphRatio K j)
    let hu := sixthActualDense_ratio_isUnit K j
    have h₁ : γ * g (actualOriginalVFrameVar K frame j) = 1 := by
      have h := congrArg g (actualSixthOldFrame_changed_ratio K frame j hj)
      change g (actualOriginalVFrameVar K actualSixthStandardFrame j * actualOriginalVFrameVar K frame j) =
        g 1 at h
      rw [map_mul, map_one, actualSixthOriginalStandardFrame_read] at h
      exact h
    have h₂ : γ * (↑hu.unit⁻¹ : OldUPrincipalV K) = 1 := by
      calc
        _ = (↑hu.unit : OldUPrincipalV K) * ↑hu.unit⁻¹ :=
          congrArg (fun x => x * (↑hu.unit⁻¹ : OldUPrincipalV K)) hu.unit_spec.symm
        _ = _ := by simp
    exact hu.mul_left_cancel (h₁.trans h₂.symm)

def actualSixthOriginalVOnCommonRead (frame : Fin 4 → Bool) :
    ResidualAmbient K →+* OldUPrincipalV K :=
  MvPolynomial.eval₂Hom (universalOldVToSixth K)
    (sixthActualAlternateDenseVar K (actualSixthRelativeFrameFlip frame))

theorem actualSixthOriginalVOnCommon_read_C (frame : Fin 4 → Bool) (a : OldVChart K) :
    actualSixthOriginalVOnCommonRead K frame (MvPolynomial.C a) = universalOldVToSixth K a :=
  MvPolynomial.eval₂Hom_C _ _ _

theorem actualSixthOriginalVOnCommon_same_read (frame : Fin 4 → Bool) :
    (universalOldVDenseToSixth K).comp (actualOriginalVFrameRead K frame) =
      actualSixthOriginalVOnCommonRead K frame := by
  apply MvPolynomial.ringHom_ext
  · intro a
    change universalOldVDenseToSixth K (actualOriginalVFrameRead K frame (MvPolynomial.C a)) =
      actualSixthOriginalVOnCommonRead K frame (MvPolynomial.C a)
    have h : actualOriginalVFrameRead K frame (MvPolynomial.C a) = oldVOpen K a :=
      MvPolynomial.eval₂Hom_C _ _ _
    rw [h, universalOldVDenseToSixth_read, actualSixthOriginalVOnCommon_read_C]
  · intro j
    change universalOldVDenseToSixth K (actualOriginalVFrameRead K frame (MvPolynomial.X j)) =
      actualSixthOriginalVOnCommonRead K frame (MvPolynomial.X j)
    have h : actualOriginalVFrameRead K frame (MvPolynomial.X j) = actualOriginalVFrameVar K frame j :=
      MvPolynomial.eval₂Hom_X' _ _ _
    rw [h, actualSixthOriginalFrame_read_X]
    exact (MvPolynomial.eval₂Hom_X' _ _ _).symm

#print axioms actualSixthOriginalStandardFrame_read
#print axioms actualSixthOriginalFrame_read_X
#print axioms actualSixthOriginalVOnCommon_read_C
#print axioms actualSixthOriginalVOnCommon_same_read

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
