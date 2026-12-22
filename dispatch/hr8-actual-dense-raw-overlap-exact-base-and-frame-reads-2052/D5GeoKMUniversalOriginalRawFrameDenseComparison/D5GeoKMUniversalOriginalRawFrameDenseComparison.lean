import D5GeoKMUniversalFirstActualReciprocalBaseCoordinates
import D5GeoKMUniversalFirstFullWireFlipRaw
import D5GeoKMUniversalSixthActualOriginalAllFrameReadback
import D5GeoKMUniversalSixthActualReciprocalEquiv

/-! Literal comparison of the fixed dense evaluations on the two raw
first projective affine presentations, with an arbitrary four-factor
residual frame. This treats the *ambient polynomial rings* before either
first wire quotient. The old unprimed X̂,Ŷ,Ẑ, ground scalars and ordered
roots have equal values; only the first ratio is reciprocal, and the four
residual coordinates are the same marked affine frame. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth

open W4Universal UniversalResidual
universe u
variable (K : Type u) [Field K]

private theorem firstOriginalCommon_ground (a : K) :
    firstOriginalUCommon K (MvPolynomial.C (MvPolynomial.C a)) =
      firstOriginalVCommon K (MvPolynomial.C (MvPolynomial.C a)) := by
  change exactSixthVToOldVDenseU K (universalSixthChartRead K
    (firstURawToChart K (MvPolynomial.C (MvPolynomial.C a)))) =
    exactOldVDenseURead K (oldVOpen K (firstVRawToOldV K (MvPolynomial.C (MvPolynomial.C a))))
  rw [firstURawToChart_C, firstVRawToOldV_C]
  change exactSixthVToOldVDenseU K (universalSixthBaseRead K (MvPolynomial.C a)) = _
  rw [exactSixthVToOldVDenseU_base]
  have hu : exactOldUBaseToVDenseU K (MvPolynomial.C a) = exactOldVDenseUCartan K (MvPolynomial.C a) :=
    MvPolynomial.eval₂Hom_C _ _ _
  have hv : firstVBaseToOldV K (MvPolynomial.C a) = oldVCoeff K (MvPolynomial.C a) :=
    MvPolynomial.eval₂Hom_C _ _ _
  exact hu.trans (congrArg (fun b : OldVChart K => exactOldVDenseURead K (oldVOpen K b)) hv).symm

theorem firstOriginalCommon_raw_reciprocal :
    firstOriginalUCommon K = firstFullWireFlipRaw K (firstOriginalVCommon K)
      (firstOriginalUCommon K (firstFullWireRatio K)) := by
  let f := firstOriginalUCommon K
  let v := firstOriginalVCommon K
  let i := f (firstFullWireRatio K)
  let g := firstFullWireFlipRaw K v i
  have hc : f.comp (MvPolynomial.C : OldUBase K →+* FirstUProduct K) =
      g.comp (MvPolynomial.C : OldUBase K →+* FirstUProduct K) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      exact (firstOriginalCommon_ground K a).trans (firstFullWireFlipRaw_scalar K v i a).symm
    · intro j
      cases j with
      | v => exact (firstFullWireFlipRaw_ratio K v i).symm
      | z => exact (firstOriginalCommon_Z K).trans (firstFullWireFlipRaw_Z K v i).symm
      | root b => exact (firstOriginalCommon_root K b).trans (firstFullWireFlipRaw_root K v i b).symm
  change f = g
  apply MvPolynomial.ringHom_ext
  · intro a
    exact DFunLike.congr_fun hc a
  · intro j
    cases j
    · exact (firstOriginalCommon_X K).trans (firstFullWireFlipRaw_X K v i false).symm
    · exact (firstOriginalCommon_Y K).trans (firstFullWireFlipRaw_X K v i true).symm

variable [CharZero K]

theorem firstOriginalCommon_residual_frame (frame : Fin 4 → Bool) (j : Fin 4) :
    exactSixthVToOldVDenseU K (sixthActualAlternateDenseVar K (actualSixthRelativeFrameFlip frame) j) =
      exactOldVDenseURead K (actualOriginalVFrameVar K frame j) := by
  have h := congrArg (exactSixthVToOldVDenseU K) (actualSixthOriginalFrame_read_X K frame j)
  have h' := DFunLike.congr_fun (exactReciprocal_oldV_roundtrip K)
    (exactOldVDenseURead K (actualOriginalVFrameVar K frame j))
  change exactSixthVToOldVDenseU K
    (exactOldVDenseUToSixthV K (exactOldVDenseURead K (actualOriginalVFrameVar K frame j))) =
      exactOldVDenseURead K (actualOriginalVFrameVar K frame j) at h'
  rw [exactOldVDenseUToSixthV_read] at h'
  exact h.symm.trans h'

abbrev FirstOriginalReciprocalRawFour := MvPolynomial (Fin 4) (FirstUProduct K)

def firstOriginalUFrameCommon_read (frame : Fin 4 → Bool) :
    FirstOriginalReciprocalRawFour K →+* OldVDenseU K :=
  MvPolynomial.eval₂Hom (firstOriginalUCommon K)
    (fun j => exactSixthVToOldVDenseU K (sixthActualAlternateDenseVar K (actualSixthRelativeFrameFlip frame) j))

def firstOriginalVFrameCommon_read (frame : Fin 4 → Bool) :
    FirstOriginalReciprocalRawFour K →+* OldVDenseU K :=
  MvPolynomial.eval₂Hom (firstOriginalVCommon K)
    (fun j => exactOldVDenseURead K (actualOriginalVFrameVar K frame j))

/-- The whole original raw ambient evaluation agrees after applying
only the literal first-coordinate reciprocal substitution, while the
four native residual coordinates are unchanged. -/
theorem firstOriginalCommon_raw_four_reciprocal (frame : Fin 4 → Bool) :
    firstOriginalUFrameCommon_read K frame =
      MvPolynomial.eval₂Hom (firstFullWireFlipRaw K (firstOriginalVCommon K)
        (firstOriginalUCommon K (firstFullWireRatio K)))
        (fun j => exactOldVDenseURead K (actualOriginalVFrameVar K frame j)) := by
  apply MvPolynomial.ringHom_ext
  · intro a
    have h : firstOriginalUFrameCommon_read K frame (MvPolynomial.C a) = firstOriginalUCommon K a :=
      MvPolynomial.eval₂Hom_C _ _ _
    rw [h]
    exact (DFunLike.congr_fun (firstOriginalCommon_raw_reciprocal K) a).trans
      (MvPolynomial.eval₂Hom_C _ _ _).symm
  · intro j
    have h : firstOriginalUFrameCommon_read K frame (MvPolynomial.X j) =
        exactSixthVToOldVDenseU K (sixthActualAlternateDenseVar K (actualSixthRelativeFrameFlip frame) j) :=
      MvPolynomial.eval₂Hom_X' _ _ _
    rw [h, firstOriginalCommon_residual_frame]
    exact (MvPolynomial.eval₂Hom_X'
      (firstFullWireFlipRaw K (firstOriginalVCommon K) (firstOriginalUCommon K (firstFullWireRatio K)))
      (fun b : Fin 4 => exactOldVDenseURead K (actualOriginalVFrameVar K frame b)) j).symm

#print axioms firstOriginalCommon_raw_reciprocal
#print axioms firstOriginalCommon_residual_frame
#print axioms firstOriginalCommon_raw_four_reciprocal

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
