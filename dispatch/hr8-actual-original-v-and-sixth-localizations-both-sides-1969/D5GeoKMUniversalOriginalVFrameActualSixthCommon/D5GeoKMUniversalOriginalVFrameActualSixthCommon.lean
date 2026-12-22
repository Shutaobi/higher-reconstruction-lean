import D5GeoKMUniversalOriginalVFrameActualOldCommon
import D5GeoKMUniversalSixthActualOriginalAllFrameReadback
import D5GeoKMUniversalSixthActualReciprocalEquiv

/-! Compare the single actual original-v principal intersection D(P_v U)
with the same sixth V-open. This is the arrow on the actual kernel cut,
not only a pointwise equality. At every literal original affine frame its
four projective coordinates read the corresponding sixth frame, and the
old coefficient ring reads by the accepted original reciprocal arrow. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.ActualOriginalVFrameCommon

open W4Universal UniversalResidual
universe u
variable (K : Type u) [Field K] [CharZero K]

def sixthEquiv (frame : Fin 4 → Bool) : Product K frame ≃+* OldUPrincipalV K :=
  (equiv K frame).trans (exactReciprocalSixthCommonEquiv K).symm

theorem sixthEquiv_ambient (frame : Fin 4 → Bool) (a : ResidualAmbient K) :
    sixthEquiv K frame (productRead K frame (cutRead K frame a)) =
      actualSixthOriginalVOnCommonRead K frame a := by
  change exactOldVDenseUToSixthV K (equiv K frame (productRead K frame (cutRead K frame a))) = _
  rw [equiv_ambient, exactOldVDenseUToSixthV_read]
  exact DFunLike.congr_fun (actualSixthOriginalVOnCommon_same_read K frame) a

theorem sixthEquiv_C (frame : Fin 4 → Bool) (a : OldVChart K) :
    sixthEquiv K frame (productRead K frame (cutCoeff K frame a)) = universalOldVToSixth K a := by
  change sixthEquiv K frame (productRead K frame (cutRead K frame (MvPolynomial.C a))) = _
  rw [sixthEquiv_ambient, actualSixthOriginalVOnCommon_read_C]

theorem sixthEquiv_X (frame : Fin 4 → Bool) (j : Fin 4) :
    sixthEquiv K frame (productRead K frame (cutRead K frame (MvPolynomial.X j))) =
      sixthActualAlternateDenseVar K (actualSixthRelativeFrameFlip frame) j := by
  rw [sixthEquiv_ambient]
  exact MvPolynomial.eval₂Hom_X' _ _ _

#print axioms sixthEquiv
#print axioms sixthEquiv_ambient
#print axioms sixthEquiv_C
#print axioms sixthEquiv_X

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.ActualOriginalVFrameCommon
