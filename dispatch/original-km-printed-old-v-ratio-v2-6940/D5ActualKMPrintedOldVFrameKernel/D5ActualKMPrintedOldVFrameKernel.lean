import D5ActualKMPrintedOldVRatioReads
import D5GeoKMOriginalVFirstWireProductClosureIdeal

/-! On the actual old v=1 base the sixteen published ambient
polynomial homomorphisms, not only their point values, are the
literal Katz–Morrison ordered-pair evaluations. Their schematic
closure ideals therefore coincide on these original opens. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open W4Universal UniversalResidual
universe u
variable (K : Type u) [Field K] [CharZero K]

def originalKMPrintedVFrameGraphRead (frame : Fin 4 → Bool) : ResidualAmbient K →+* OldVDense K :=
  MvPolynomial.eval₂Hom (oldVOpen K) (fun j =>
    if frame j = true then originalKMPrintedVBaseDense K (originalKMPrintedVTail K j) * gInvY K
    else originalKMPrintedVBaseDense K (oldUZ K + oldUV K ^ 2) * oldInvSuffix K j.castSucc)

theorem originalKMPrintedVFrameGraphRead_native (frame : Fin 4 → Bool) :
    originalKMPrintedVFrameGraphRead K frame = actualOriginalVFrameRead K frame := by
  apply MvPolynomial.ringHom_ext
  · intro a
    simp only [originalKMPrintedVFrameGraphRead, actualOriginalVFrameRead, MvPolynomial.eval₂Hom_C]
  · intro j
    rw [originalKMPrintedV_frame_ratio K frame j]
    exact MvPolynomial.eval₂Hom_X' _ _ _

theorem originalKMPrintedVFrameGraph_kernel (frame : Fin 4 → Bool) :
    RingHom.ker (originalKMPrintedVFrameGraphRead K frame) =
      RingHom.ker (actualOriginalVFrameRead K frame) :=
  congrArg RingHom.ker (originalKMPrintedVFrameGraphRead_native K frame)

#print axioms originalKMPrintedVFrameGraphRead_native
#print axioms originalKMPrintedVFrameGraph_kernel
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
