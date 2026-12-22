import D5GeoKMUniversalOriginalWholeVRawFramePvUCut
import D5GeoKMUniversalOriginalRawFrameDenseComparison

/-! The whole raw v frame used in the original ambient graph closure
and its actual U·P_v dense evaluation are literally the v coefficient
and four marked residual readings of the before-wire comparison.
The normalized whole v frame kernel correspondence therefore does
not require throwing away the complement of U·P_v. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth

open W4Universal UniversalResidual
universe u
variable (K : Type u) [Field K] [CharZero K]

local instance originalWholeVCompareAmbientRing : CommRing (FirstVWholeRawFrameAmbient K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := FirstUProduct K)

omit [CharZero K] in
theorem firstVWholeRawDense_original_common (frame : Fin 4 → Bool) :
    firstVWholeRawFramePvURead K frame = firstOriginalVFrameCommon_read K frame := by
  apply MvPolynomial.ringHom_ext
  · intro a
    change exactOldVDenseURead K (actualOriginalVFrameRead K frame
      (MvPolynomial.map (firstVRawToOldV K) (MvPolynomial.C a))) =
        firstOriginalVFrameCommon_read K frame (MvPolynomial.C a)
    rw [MvPolynomial.map_C]
    have hu : actualOriginalVFrameRead K frame (MvPolynomial.C (firstVRawToOldV K a)) =
        oldVOpen K (firstVRawToOldV K a) := MvPolynomial.eval₂Hom_C _ _ _
    have hv : firstOriginalVFrameCommon_read K frame (MvPolynomial.C a) = firstOriginalVCommon K a :=
      MvPolynomial.eval₂Hom_C _ _ _
    rw [hu, hv]
    rfl
  · intro j
    change exactOldVDenseURead K (actualOriginalVFrameRead K frame
      (MvPolynomial.map (firstVRawToOldV K) (MvPolynomial.X j))) =
        firstOriginalVFrameCommon_read K frame (MvPolynomial.X j)
    rw [MvPolynomial.map_X]
    have hu : actualOriginalVFrameRead K frame (MvPolynomial.X j) = actualOriginalVFrameVar K frame j :=
      MvPolynomial.eval₂Hom_X' _ _ _
    have hv : firstOriginalVFrameCommon_read K frame (MvPolynomial.X j) =
        exactOldVDenseURead K (actualOriginalVFrameVar K frame j) := MvPolynomial.eval₂Hom_X' _ _ _
    rw [hu, hv]

theorem firstVWholeRawDense_original_common_kernel (frame : Fin 4 → Bool) :
    RingHom.ker (firstOriginalVFrameCommon_read K frame) =
      Ideal.comap (firstVWholeRawFrameNormalizedMap K) (RingHom.ker (actualOriginalVFrameRead K frame)) := by
  rw [← firstVWholeRawDense_original_common K frame, firstVWholeRawFramePvURead_kernel]

#print axioms firstVWholeRawDense_original_common
#print axioms firstVWholeRawDense_original_common_kernel

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
