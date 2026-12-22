import D5ActualKMSpinPlusWallULocalizedAxis
import D5ActualKMSpinPlusWallUOriginalAmbientPushout

/-! The localized monic cut is precisely the original sixth source
morphism. Equality is checked on the whole original localized ring,
not only on the old fixed scalar or a dense field point. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
universe u
variable (K : Type u) [Field K] [CharZero K]

theorem actualKMSpinPlusWallULocalizedAxis_reads_original :
    (actualKMSpinPlusWallULocalizedAxis K).comp (actualKMSpinPlusWallUOriginalToAmbient K) =
      actualKMSpinPlusWallOriginalUSixthRead K := by
  let e := oldUPuEliminationEquiv K
  let f := actualKMSpinPlusWallULocalizedAxis K
  let m := actualKMSpinPlusWallUOriginalToAmbient K
  have h : (f.comp m).comp e.symm.toRingHom = actualKMSpinPlusWallUSixthOpenRead K := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (oldUPu K * oldUH K))
    apply RingHom.ext
    intro x
    have hx : e.symm (oldUBasePuHRead K x) = oldUBaseToPu K x :=
      e.injective ((e.apply_symm_apply _).trans (oldUPuElimination_read K x).symm)
    change f (m (e.symm (oldUBasePuHRead K x))) =
      actualKMSpinPlusWallUSixthOpenRead K (oldUBasePuHRead K x)
    rw [hx,actualKMSpinPlusWallUOriginalToAmbient_read,actualKMSpinPlusWallULocalizedAxis_base,
      actualKMSpinPlusWallUSixthOpenRead_base]
    exact congrArg (algebraMap (Polynomial (ActualKMSpinPlusWallBase K)) (ActualKMSpinPlusWallUSixthOpen K))
      (RingHom.congr_fun (actualKMSpinPlusWallUPlaneAxis_reads_original K) x)
  apply RingHom.ext
  intro y
  obtain ⟨z,rfl⟩ := e.symm.surjective y
  change f (m (e.symm z)) = actualKMSpinPlusWallUSixthOpenRead K (e (e.symm z))
  rw [e.apply_symm_apply]
  exact RingHom.congr_fun h z

#print axioms actualKMSpinPlusWallULocalizedAxis_reads_original
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
