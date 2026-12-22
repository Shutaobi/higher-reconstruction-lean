import D5GeoKMUniversalOriginalRawUFramePuRestriction
import D5GeoKMUniversalOriginalRawFrameDenseComparison

/-! Identify the two exact definitions of the whole raw u-frame dense
evaluation before any quotient: the first one defining the actual
whole raw P_u cut; the second one defining the common before-wire
ambient comparison. This is an equality on every original raw
polynomial, not a comparison only after picking values on points. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth

universe u
variable (K : Type u) [Field K] [CharZero K]

theorem firstURawWholeDense_original_common (frame : Fin 4 → Bool) :
    firstURawWholeDenseRead K (actualSixthRelativeFrameFlip frame) =
      (exactOldVDenseUToSixthV K).comp (firstOriginalUFrameCommon_read K frame) := by
  let φ := actualSixthRelativeFrameFlip frame
  let S := universalSixthChartRead K
  let p := firstUProductPuToSixth K
  let f := firstURawToChart K
  let e := exactOldVDenseUToSixthV K
  let e' := exactSixthVToOldVDenseU K
  let m : FirstURawWholeResidualAmbient K →+* FirstUSixthWholeAmbient K :=
    MvPolynomial.map (algebraMap (FirstUProduct K) (firstUProductOriginalPu K))
  change firstURawWholeDenseRead K φ = e.comp (firstOriginalUFrameCommon_read K frame)
  apply MvPolynomial.ringHom_ext
  · intro a
    change (sixthActualAlternateDenseRead K φ)
      (MvPolynomial.map p (m (MvPolynomial.C a))) =
      e (firstOriginalUFrameCommon_read K frame (MvPolynomial.C a))
    have hm : m (MvPolynomial.C a) =
        MvPolynomial.C (algebraMap (FirstUProduct K) (firstUProductOriginalPu K) a) := MvPolynomial.map_C _ _
    rw [hm, MvPolynomial.map_C]
    have hl : sixthActualAlternateDenseRead K φ
        (MvPolynomial.C (p (algebraMap (FirstUProduct K) (firstUProductOriginalPu K) a))) =
          oldUPrincipalVRead K (p (algebraMap (FirstUProduct K) (firstUProductOriginalPu K) a)) :=
      MvPolynomial.eval₂Hom_C _ _ _
    have hr : firstOriginalUFrameCommon_read K frame (MvPolynomial.C a) = firstOriginalUCommon K a :=
      MvPolynomial.eval₂Hom_C _ _ _
    rw [hl, hr]
    have hp : p (algebraMap (FirstUProduct K) (firstUProductOriginalPu K) a) =
        oldUPrincipalRead K (f a) := by
      change firstUProductPuToSixth K (algebraMap (FirstUProduct K) (firstUProductOriginalPu K) a) =
        oldUPrincipalRead K (firstURawToChart K a)
      unfold firstUProductPuToSixth
      apply IsLocalization.Away.lift_eq
    rw [hp]
    change S (f a) = e (e' (S (f a)))
    exact (DFunLike.congr_fun (exactReciprocal_sixth_roundtrip K) (S (f a))).symm
  · intro j
    change (sixthActualAlternateDenseRead K φ) (MvPolynomial.map p (m (MvPolynomial.X j))) =
      e (firstOriginalUFrameCommon_read K frame (MvPolynomial.X j))
    have hm : m (MvPolynomial.X j) = MvPolynomial.X j := MvPolynomial.map_X _ _
    rw [hm, MvPolynomial.map_X]
    have hl : sixthActualAlternateDenseRead K φ (MvPolynomial.X j) = sixthActualAlternateDenseVar K φ j :=
      MvPolynomial.eval₂Hom_X' _ _ _
    have hr : firstOriginalUFrameCommon_read K frame (MvPolynomial.X j) =
        e' (sixthActualAlternateDenseVar K φ j) := MvPolynomial.eval₂Hom_X' _ _ _
    rw [hl, hr]
    exact (DFunLike.congr_fun (exactReciprocal_sixth_roundtrip K) (sixthActualAlternateDenseVar K φ j)).symm

theorem firstURawWholeDense_original_common_kernel (frame : Fin 4 → Bool) :
    RingHom.ker (firstURawWholeDenseRead K (actualSixthRelativeFrameFlip frame)) =
      RingHom.ker (firstOriginalUFrameCommon_read K frame) := by
  rw [firstURawWholeDense_original_common, RingHom.ker_comp_of_injective _
    (exactReciprocalSixthCommonEquiv K).symm.injective]

#print axioms firstURawWholeDense_original_common
#print axioms firstURawWholeDense_original_common_kernel

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
