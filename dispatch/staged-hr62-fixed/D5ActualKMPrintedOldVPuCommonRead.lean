import D5ActualKMPrintedOldVFrameKernel
import D5ActualKMPrintedOldPuFrameKernel
import D5GeoKMUniversalSixthActualOriginalAllFrameReadback

/-! The two literal printed residual evaluators agree as ring maps
on the same named U/V overlap. The actual reciprocal coefficient
map is retained, so the first ratio and all Cartan generators are
read on the original leg rather than renormalized. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open W4Universal UniversalResidual
universe u
variable (K : Type u) [Field K] [CharZero K]

def originalKMPrintedPuOnOldVCommonRead (frame : Fin 4 → Bool) :
    ResidualAmbient K →+* OldUPrincipalV K :=
  MvPolynomial.eval₂Hom (universalOldVToSixth K)
    (originalKMPrintedPuFrameVar K (actualSixthRelativeFrameFlip frame))

theorem originalKMPrintedPuOnOldVCommonRead_C (frame : Fin 4 → Bool) (a : OldVChart K) :
    originalKMPrintedPuOnOldVCommonRead K frame (MvPolynomial.C a) = universalOldVToSixth K a :=
  MvPolynomial.eval₂Hom_C _ _ _

theorem originalKMPrintedVFrameGraphRead_on_Pu (frame : Fin 4 → Bool) :
    (universalOldVDenseToSixth K).comp (originalKMPrintedVFrameGraphRead K frame) =
      originalKMPrintedPuOnOldVCommonRead K frame := by
  have h : originalKMPrintedPuFrameVar K (actualSixthRelativeFrameFlip frame) =
      sixthActualAlternateDenseVar K (actualSixthRelativeFrameFlip frame) :=
    funext (originalKMPrintedPuFrameVar_native K (actualSixthRelativeFrameFlip frame))
  rw [originalKMPrintedVFrameGraphRead_native, actualSixthOriginalVOnCommon_same_read,
    originalKMPrintedPuOnOldVCommonRead, h, actualSixthOriginalVOnCommonRead]

#print axioms originalKMPrintedPuOnOldVCommonRead_C
#print axioms originalKMPrintedVFrameGraphRead_on_Pu
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
