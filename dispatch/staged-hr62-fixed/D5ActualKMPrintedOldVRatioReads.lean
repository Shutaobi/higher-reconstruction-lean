import D5GeoKMUniversalFirstActualVCutForward
import D5GeoKMUniversalOriginalVFrameCutCover
import D5GeoKMUniversalSixthActualOriginalPairScaling

/-! Katz–Morrison §4, p.22, on the literal old v=1 chart. The
numerator is the actual Z+U² read from the original polynomial
variables. Each denominator is the ordered printed tail before
any arc or completion. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open W4Universal UniversalResidual
open scoped BigOperators
universe u
variable (K : Type u) [Field K]

abbrev originalKMPrintedVBaseDense : OldUBase K →+* OldVDense K :=
  (oldVOpen K).comp (firstVBaseToOldV K)

def originalKMPrintedVTail (j : Fin 4) : OldUBase K :=
  ∏ k ∈ universalSixthTailIndices j, (oldUV K + oldURoot K k)

theorem originalKMPrintedV_gY :
    originalKMPrintedVBaseDense K (oldUZ K + oldUV K ^ 2) = gY K :=
  congrArg (oldVOpen K) (firstVBase_read_Y K)

theorem originalKMPrintedV_suffix (j : Fin 4) :
    originalKMPrintedVBaseDense K (originalKMPrintedVTail K j) =
      gCoeff K (suffixAt K j.castSucc) := by
  have tail : suffixAt K j.castSucc = ∏ k ∈ universalSixthTailIndices j, ell K k := by
    rw [universalSixthTailIndices, Finset.prod_filter, Fin.prod_univ_five]
    rfl
  rw [tail]
  simp only [originalKMPrintedVTail, map_prod]
  apply Finset.prod_congr rfl
  intro k _
  change oldVOpen K (firstVBaseToOldV K (oldUV K + oldURoot K k)) =
    oldVOpen K (oldVCoeff K (ell K k))
  apply congrArg (oldVOpen K)
  simp only [map_add, firstVBase_read_U, firstVBase_read_root, ell, originalOldVU]

variable [CharZero K]

theorem originalKMPrintedV_frame_ratio (frame : Fin 4 → Bool) (j : Fin 4) :
    actualOriginalVFrameRead K frame (MvPolynomial.X j) =
      if frame j = true then originalKMPrintedVBaseDense K (originalKMPrintedVTail K j) * gInvY K
      else originalKMPrintedVBaseDense K (oldUZ K + oldUV K ^ 2) * oldInvSuffix K j.castSucc := by
  change MvPolynomial.eval₂Hom (oldVOpen K) (actualOriginalVFrameVar K frame) (MvPolynomial.X j) = _
  rw [MvPolynomial.eval₂Hom_X', actualOriginalVFrameVar, originalKMPrintedV_gY, originalKMPrintedV_suffix]

#print axioms originalKMPrintedV_gY
#print axioms originalKMPrintedV_suffix
#print axioms originalKMPrintedV_frame_ratio
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
