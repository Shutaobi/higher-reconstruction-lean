import D5GeoKMFixedDenseReadLocalizationIdeal
import D5GeoKMUniversalOriginalRawWholeUToCommonComparison

/-! On the actual u / Pu raw ambient compare its literal ring map
to the named sixth product ring with ordinary extension of the
whole original graph ideal. The dense map's fixed comparison is
used only to match the same old kernel. No V in the source is
inverted and no new closure is formed after specialization. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth

open W4Universal
universe u
variable (K : Type u) [Field K] [CharZero K]

local instance originalRawPuGraphIdealAmbientRing : CommRing (FirstOriginalReciprocalRawFour K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := FirstUProduct K)
local instance originalRawPuGraphIdealLocusRing : CommRing (FirstURawWholeAmbientPu K) :=
  inferInstanceAs (CommRing (Localization.Away (firstURawWholePuDen K)))

private theorem originalRawPuIdeal_dense_factor (f : Fin 4 → Bool) :
    (firstURawWholePuDenseRead K (actualSixthRelativeFrameFlip f)).comp (firstURawWholeAmbientPuRead K) =
      firstURawWholeDenseRead K (actualSixthRelativeFrameFlip f) := by
  apply RingHom.ext
  intro a
  change firstURawOnPuDenseRead K (actualSixthRelativeFrameFlip f)
    (firstURawWholePuPresentation K (firstURawWholeAmbientPuRead K a)) =
    firstURawOnPuDenseRead K (actualSixthRelativeFrameFlip f) (firstURawWholePuMap K a)
  rw [firstURawWholePuPresentation_reads]

theorem originalRawPuLocalized_kernel_extension (f : Fin 4 → Bool) :
    RingHom.ker (firstURawWholePuDenseRead K (actualSixthRelativeFrameFlip f)) =
      (RingHom.ker (firstOriginalUFrameCommon_read K f)).map (firstURawWholeAmbientPuRead K) := by
  have h := ActualGraphCut.fixed_dense_read_localization_kernel_map
    (firstURawWholeDenseRead K (actualSixthRelativeFrameFlip f)) (firstURawWholePuDen K)
    (firstURawWholePuDenseRead K (actualSixthRelativeFrameFlip f)) (originalRawPuIdeal_dense_factor K f)
  exact h.trans (congrArg (Ideal.map (firstURawWholeAmbientPuRead K))
    (firstURawWholeDense_original_common_kernel K f))

theorem originalRawPuNormalized_kernel_extension (f : Fin 4 → Bool) :
    RingHom.ker (firstURawOnPuDenseRead K (actualSixthRelativeFrameFlip f)) =
      ((RingHom.ker (firstOriginalUFrameCommon_read K f)).map (firstURawWholeAmbientPuRead K)).map
        (firstURawWholePuPresentation K).toRingHom := by
  let e := firstURawWholePuPresentation K
  let g := firstURawOnPuDenseRead K (actualSixthRelativeFrameFlip f)
  calc
    _ = Ideal.map e.toRingHom (Ideal.comap e.toRingHom (RingHom.ker g)) :=
      (Ideal.map_comap_of_surjective e.toRingHom e.surjective (RingHom.ker g)).symm
    _ = Ideal.map e.toRingHom (RingHom.ker (firstURawWholePuDenseRead K (actualSixthRelativeFrameFlip f))) :=
      congrArg (Ideal.map e.toRingHom) (RingHom.comap_ker g e.toRingHom)
    _ = _ := congrArg (Ideal.map e.toRingHom) (originalRawPuLocalized_kernel_extension K f)

#print axioms originalRawPuLocalized_kernel_extension
#print axioms originalRawPuNormalized_kernel_extension

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
