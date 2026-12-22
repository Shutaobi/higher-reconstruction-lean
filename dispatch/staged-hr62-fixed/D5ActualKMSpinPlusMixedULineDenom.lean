import D5ActualKMSpinPlusMixedWallUPrincipal
import D5ActualKMSpinPlusMixedULineSecondLocalization
import D5ActualKMSpinPlusWallULocalizedAxis

/-! The old denominator of the genuine U→mixed face descends
through the actual U wall and its curve cut to the actual line's u. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
universe u
variable (K : Type u) [Field K] [CharZero K]

theorem actualKMSpinPlusMixedWallUDenom_reads :
    actualKMSpinPlusMixedWallUDenom K =
      algebraMap (ActualKMSpinPlusWallUPlane K) (ActualKMSpinPlusWallUAmbientOpen K) (MvPolynomial.X false) :=
  (actualKMSpinPlusWallUOriginalToAmbient_read K (oldUV K)).trans
    (congrArg (algebraMap (ActualKMSpinPlusWallUPlane K) (ActualKMSpinPlusWallUAmbientOpen K))
      (actualKMSpinPlusWallUPlaneRead_u K))

theorem actualKMSpinPlusMixedULineDenom_reads :
    actualKMSpinPlusWallULocalizedAxis K (actualKMSpinPlusMixedWallUDenom K) =
      actualKMSpinPlusMixedULineCoordinate K := by
  rw [actualKMSpinPlusMixedWallUDenom_reads, actualKMSpinPlusWallULocalizedAxis_base]
  exact congrArg (algebraMap (Polynomial (ActualKMSpinPlusWallBase K)) (ActualKMSpinPlusWallUSixthOpen K))
    (actualWallUPlaneAxisMap_u (actualKMSpinPlusWallUAxisZ K))

#print axioms actualKMSpinPlusMixedWallUDenom_reads
#print axioms actualKMSpinPlusMixedULineDenom_reads
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
