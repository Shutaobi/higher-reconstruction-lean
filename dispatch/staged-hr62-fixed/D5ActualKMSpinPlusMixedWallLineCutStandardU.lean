import D5ActualKMSpinPlusMixedULineStdCut
import D5ActualKMSpinPlusMixedWallLineCutURead

/-! The true original mixed line cut is literally the localization of
the checked U axis cut, in the actual principal ring coordinates. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
universe u
variable (K : Type u) [Field K] [CharZero K]

theorem actualKMSpinPlusMixedWallLineCut_standardU :
    (actualKMSpinPlusMixedWallLineCut K).comp (actualKMSpinPlusMixedWallUPrincipalEquiv K).toRingHom =
      (actualKMSpinPlusMixedULineStdEquiv K).toRingHom.comp (actualKMSpinPlusMixedULineStdCut K) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (actualKMSpinPlusMixedWallUDenom K))
  apply RingHom.ext
  intro a
  change actualKMSpinPlusMixedWallLineCut K (actualKMSpinPlusMixedWallUPrincipalEquiv K
    (algebraMap _ _ a)) = actualKMSpinPlusMixedULineStdEquiv K
      (actualKMSpinPlusMixedULineStdCut K (algebraMap _ _ a))
  rw [actualKMSpinPlusMixedWallUPrincipalEquiv_reads, actualKMSpinPlusMixedULineStdCut_reads,
    actualKMSpinPlusMixedULineStdEquiv_reads]
  exact RingHom.congr_fun (actualKMSpinPlusMixedWallLineCut_reads_U K) a

#print axioms actualKMSpinPlusMixedWallLineCut_standardU
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
