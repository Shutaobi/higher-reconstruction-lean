import D5GeoKMUniversalOriginalVFrameActualPrimeOpenCover
import D5GeoKMOriginalResidualGraphTransition

/-! For an arbitrary original v frame and a named pivot, the same
ambient involution carries each normalized coordinate to the
literal reciprocal, exactly on the already specified principal
intersection. No choice of a new old dense graph is made. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalResidual
open W4Universal OriginalRatioAmbient
universe u
variable (K : Type u) [Field K] [CharZero K]

theorem actualOriginalVChangingSlots_mem (frame : Fin 4 → Bool) (r : Fin 5) (j : Fin 4) :
    j ∈ actualOriginalVChangingSlots frame r ↔ frame j ≠ actualOriginalVFrameOfPivot r j := by
  simp only [actualOriginalVChangingSlots, Finset.mem_filter, Finset.mem_univ, true_and]

private theorem actualOriginalVTailRatio_pair (j : Fin 4) :
    (gY K * oldInvSuffix K j.castSucc) * (gCoeff K (suffixAt K j.castSucc) * gInvY K) = 1 := by
  calc
    _ = (gY K * gInvY K) * (gCoeff K (suffixAt K j.castSucc) * oldInvSuffix K j.castSucc) := by
      ac_rfl
    _ = 1 := by rw [universal_w4_old_dense_y_unit, oldSuffixMulInv, one_mul]

theorem actualOriginalVFrame_coord_flip (frame : Fin 4 → Bool) (r : Fin 5) (j : Fin 4)
    (hj : j ∈ actualOriginalVChangingSlots frame r) :
    actualOriginalVFrameVar K frame j * originalDenseRatioAt K r j = 1 := by
  have hf := (actualOriginalVChangingSlots_mem frame r j).mp hj
  by_cases h : j.castSucc < r
  · have ht : frame j ≠ true := by simpa [actualOriginalVFrameOfPivot, h] using hf
    rw [actualOriginalVFrameVar, if_neg ht, originalDenseRatioAt, if_pos h]
    exact actualOriginalVTailRatio_pair K j
  · have ht : frame j ≠ false := by simpa [actualOriginalVFrameOfPivot, h] using hf
    rw [actualOriginalVFrameVar, if_pos (Bool.ne_false_iff.mp ht), originalDenseRatioAt, if_neg h]
    exact (mul_comm _ _).trans (actualOriginalVTailRatio_pair K j)

omit [CharZero K] in
theorem actualOriginalVFrame_coord_fixed (frame : Fin 4 → Bool) (r : Fin 5) (j : Fin 4)
    (hj : j ∉ actualOriginalVChangingSlots frame r) :
    actualOriginalVFrameVar K frame j = originalDenseRatioAt K r j := by
  have hf : frame j = actualOriginalVFrameOfPivot r j :=
    not_not.mp (fun h => hj ((actualOriginalVChangingSlots_mem frame r j).mpr h))
  by_cases h : j.castSucc < r
  · have ht : frame j = true := by simpa [actualOriginalVFrameOfPivot, h] using hf
    rw [actualOriginalVFrameVar, if_pos ht, originalDenseRatioAt, if_pos h]
  · have ht : frame j = false := by simpa [actualOriginalVFrameOfPivot, h] using hf
    rw [actualOriginalVFrameVar, if_neg (Bool.eq_false_iff.mp ht), originalDenseRatioAt, if_neg h]

def originalVFrameDenseOnPivotOverlap (frame : Fin 4 → Bool) (r : Fin 5) :
    AmbientOverlap K (actualOriginalVChangingSlots frame r) →+* OldVDense K :=
  (localizedGraphGamma K r (actualOriginalVChangingSlots frame r)).comp
    (ambientProjectiveSwitch K (actualOriginalVChangingSlots frame r))

theorem actualOriginalVFrame_graph_overlap_read (frame : Fin 4 → Bool) (r : Fin 5) :
    (originalVFrameDenseOnPivotOverlap K frame r).comp
        (ambientOpen K (actualOriginalVChangingSlots frame r)) = actualOriginalVFrameRead K frame := by
  let J := actualOriginalVChangingSlots frame r
  let F := localizedGraphGamma K r J
  let t := ambientProjectiveSwitch K J
  let f := actualOriginalVFrameRead K frame
  apply MvPolynomial.ringHom_ext
  · intro a
    change F (t (ambientOpen K J (MvPolynomial.C a))) = f (MvPolynomial.C a)
    rw [ambientProjectiveSwitch_C, localizedGraphGamma_C]
    exact (MvPolynomial.eval₂Hom_C _ _ _).symm
  · intro j
    change F (t (ratioCoordinate K J j)) = f (MvPolynomial.X j)
    have hf : f (MvPolynomial.X j) = actualOriginalVFrameVar K frame j :=
      MvPolynomial.eval₂Hom_X' _ _ _
    rw [ambientProjectiveSwitch_ratio, switchedCoordinate, hf]
    by_cases hj : j ∈ J
    · rw [if_pos hj]
      let b := originalDenseRatioAt K r j
      let a := actualOriginalVFrameVar K frame j
      have h₁ : b * a = 1 := (mul_comm _ _).trans (actualOriginalVFrame_coord_flip K frame r j hj)
      have h₂ : b * F (inverseRatioCoordinate K J j) = 1 := by
        have h := congrArg F (ratioCoordinate_mul_inverse K J j hj)
        change F (ratioCoordinate K J j * inverseRatioCoordinate K J j) = F 1 at h
        rw [map_mul, localizedGraphGamma_X, map_one] at h
        exact h
      exact (isUnit_of_mul_eq_one b a h₁).mul_left_cancel (h₂.trans h₁.symm)
    · rw [if_neg hj, localizedGraphGamma_X]
      exact (actualOriginalVFrame_coord_fixed K frame r j hj).symm

#print axioms actualOriginalVFrame_coord_flip
#print axioms actualOriginalVFrame_coord_fixed
#print axioms actualOriginalVFrame_graph_overlap_read

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalResidual
