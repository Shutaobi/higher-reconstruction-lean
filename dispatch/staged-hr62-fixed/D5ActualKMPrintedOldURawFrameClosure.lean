import D5ActualKMPrintedOldPuFrameKernel
import D5GeoKMUniversalOriginalRawWholeUToCommonComparison

/-! Restrict the printed Pu evaluator to the entire original raw U
ambient, before inverting Pu. Its kernel on that whole ambient is
the actual original common-dense graph kernel in each U frame. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
universe u
variable (K : Type u) [Field K] [CharZero K]

local instance printedWholeUOriginalRawRing : CommRing (FirstOriginalReciprocalRawFour K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := FirstUProduct K)

def originalKMPrintedURawFrameRead (f : Fin 4 → Bool) :
    FirstOriginalReciprocalRawFour K →+* OldUPrincipalV K :=
  (originalKMPrintedPuFrameRead K (actualSixthRelativeFrameFlip f)).comp
    (firstURawWholePuMap K)

theorem originalKMPrintedURawFrameRead_native (f : Fin 4 → Bool) :
    originalKMPrintedURawFrameRead K f =
      firstURawWholeDenseRead K (actualSixthRelativeFrameFlip f) := by
  change (originalKMPrintedPuFrameRead K (actualSixthRelativeFrameFlip f)).comp
      (firstURawWholePuMap K) =
    (firstURawOnPuDenseRead K (actualSixthRelativeFrameFlip f)).comp
      (firstURawWholePuMap K)
  exact congrArg (fun h : FirstUSixthWholeAmbient K →+* OldUPrincipalV K =>
    h.comp (firstURawWholePuMap K))
    (originalKMPrintedPuFrameRead_native K (actualSixthRelativeFrameFlip f))

theorem originalKMPrintedURawFrame_kernel (f : Fin 4 → Bool) :
    RingHom.ker (originalKMPrintedURawFrameRead K f) =
      RingHom.ker (firstOriginalUFrameCommon_read K f) :=
  (congrArg RingHom.ker (originalKMPrintedURawFrameRead_native K f)).trans
    (firstURawWholeDense_original_common_kernel K f)

#print axioms originalKMPrintedURawFrameRead_native
#print axioms originalKMPrintedURawFrame_kernel
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
