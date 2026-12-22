import D5ActualKMPrintedOldVFrameKernel
import D5GeoKMOriginalVFirstWireProductClosureIdeal

/-! Move the printed old V comparison through the original coefficient
projection, before quotienting its first wire incidence. The target
is the literal published V raw frame closure, over its original
ambient ring and with no scalar change. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open W4Universal UniversalResidual
universe u
variable (K : Type u) [Field K]

local instance originalKMPrintedVRawRing : CommRing (FirstOriginalReciprocalRawFour K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := FirstUProduct K)
local instance originalKMPrintedVResidualRing : CommRing (ResidualAmbient K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := OldVChart K)

def originalKMPrintedVRawFrameRead (frame : Fin 4 → Bool) :
    FirstOriginalReciprocalRawFour K →+* OldVDense K :=
  (originalKMPrintedVFrameGraphRead K frame).comp (firstVWholeRawFrameNormalizedMap K)

variable [CharZero K]

theorem originalKMPrintedVRawFrame_kernel (frame : Fin 4 → Bool) :
    RingHom.ker (originalKMPrintedVRawFrameRead K frame) =
      RingHom.ker (firstOriginalVFrameCommon_read K frame) := by
  calc
    _ = (RingHom.ker (originalKMPrintedVFrameGraphRead K frame)).comap
        (firstVWholeRawFrameNormalizedMap K) :=
      (RingHom.comap_ker (originalKMPrintedVFrameGraphRead K frame)
        (firstVWholeRawFrameNormalizedMap K)).symm
    _ = (RingHom.ker (actualOriginalVFrameRead K frame)).comap
        (firstVWholeRawFrameNormalizedMap K) :=
      congrArg (fun I : Ideal (ResidualAmbient K) => I.comap (firstVWholeRawFrameNormalizedMap K))
        (originalKMPrintedVFrameGraph_kernel K frame)
    _ = _ := (firstVWholeRawDense_original_common_kernel K frame).symm

local instance originalKMPrintedVRawClosureRing (frame : Fin 4 → Bool) :
    CommRing (OriginalRawFrameClosureRing K true frame) :=
  Ideal.Quotient.commRing (RingHom.ker (wholeRawSameSideBaseDense K true frame))

def originalKMPrintedVRawClosureEquiv (frame : Fin 4 → Bool) :
    (FirstOriginalReciprocalRawFour K ⧸ RingHom.ker (originalKMPrintedVRawFrameRead K frame)) ≃+*
      OriginalRawFrameClosureRing K true frame :=
  Ideal.quotEquivOfEq (originalKMPrintedVRawFrame_kernel K frame)

theorem originalKMPrintedVRawClosureEquiv_ambient (frame : Fin 4 → Bool)
    (a : FirstOriginalReciprocalRawFour K) :
    originalKMPrintedVRawClosureEquiv K frame
      (Ideal.Quotient.mk (RingHom.ker (originalKMPrintedVRawFrameRead K frame)) a) =
        ActualGraphCut.cutRead (firstOriginalVFrameCommon_read K frame) a := by
  rw [originalKMPrintedVRawClosureEquiv, Ideal.quotEquivOfEq_mk]
  rfl

#print axioms originalKMPrintedVRawFrame_kernel
#print axioms originalKMPrintedVRawClosureEquiv_ambient
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
