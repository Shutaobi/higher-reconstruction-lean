import D5GeoKMOriginalBareFirstRatioResidualMarks
import HROriginalKMRawUCoverNativeOpens
import HROriginalKMRawGraphPrincipalOpens

/-! The exact native original whole U and V first openings have the
same residual principal marks under their real reciprocal equivalence.
Thus both unit and prime nonvanishing transfer without extra localization. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth

open HROriginalKMRawUCoverNativeOpens HROriginalKMRawGraphPrincipalOpens
universe u
variable (K : Type u) [Field K] [CharZero K]

local instance rawUVNativeMarkAmbient : CommRing (FirstOriginalReciprocalRawFour K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := FirstUProduct K)
local instance rawUVNativeMarkClosureRing (s : Bool) (f : Fin 4 → Bool) :
    CommRing (OriginalRawFrameClosureRing K s f) :=
  Ideal.Quotient.commRing (RingHom.ker (wholeRawSameSideBaseDense K s f))

private theorem wholeNativeUV_rawMark (f : Fin 4 → Bool) (J : Finset (Fin 4)) :
    actualRawUVRingRead K f (rawSameSideDen K false f J) =
      Ideal.Quotient.mk (RingHom.ker (originalRawUWholeFirstRatioDense K f))
        (originalRawWholeFirstRatioRead K (originalBareFirstResidualProduct K J)) := by
  let e := originalRawUWholeFirstRatioCutEquiv K f
  apply e.injective
  change e (e.symm (algebraMap (OriginalRawFrameClosureRing K false f)
      (Localization.Away (actualRawUVmark K f))
      (ActualGraphCut.cutRead (firstOriginalUFrameCommon_read K f) (originalBareFirstResidualProduct K J)))) = _
  rw [RingEquiv.apply_symm_apply]
  exact (originalRawUWholeFirstRatioCutEquiv_mk K f (originalBareFirstResidualProduct K J)).symm

private theorem wholeNativeVFirst_rawMark (f : Fin 4 → Bool) (J : Finset (Fin 4)) :
    actualRawVFirstOpenRead K f (rawSameSideDen K true f J) =
      Ideal.Quotient.mk (RingHom.ker (originalRawVWholeFirstRatioDense K f))
        (originalRawWholeFirstRatioRead K (originalBareFirstResidualProduct K J)) := by
  let e := originalRawVWholeFirstRatioCutEquiv K f
  apply e.injective
  change e (e.symm (algebraMap (OriginalRawFrameClosureRing K true f)
      (Localization.Away (actualRawVFirstOpenMark K f))
      (ActualGraphCut.cutRead (firstOriginalVFrameCommon_read K f) (originalBareFirstResidualProduct K J)))) = _
  rw [RingEquiv.apply_symm_apply]
  exact (originalRawVWholeFirstRatioCutEquiv_mk K f (originalBareFirstResidualProduct K J)).symm

theorem actualRawUVNativeResidualMark_reads (f : Fin 4 → Bool) (J : Finset (Fin 4)) :
    originalRawWholeFirstRatioTransition K f (actualRawUVRingRead K f (rawSameSideDen K false f J)) =
      actualRawVFirstOpenRead K f (rawSameSideDen K true f J) := by
  rw [wholeNativeUV_rawMark, wholeNativeVFirst_rawMark]
  exact originalRawWholeFirstRatioTransition_residualProduct K f J

theorem actualRawUVNativeResidualMark_reads_symm (f : Fin 4 → Bool) (J : Finset (Fin 4)) :
    (originalRawWholeFirstRatioTransition K f).symm (actualRawVFirstOpenRead K f (rawSameSideDen K true f J)) =
      actualRawUVRingRead K f (rawSameSideDen K false f J) :=
  by rw [← actualRawUVNativeResidualMark_reads, RingEquiv.symm_apply_apply]

#print axioms actualRawUVNativeResidualMark_reads
#print axioms actualRawUVNativeResidualMark_reads_symm

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
