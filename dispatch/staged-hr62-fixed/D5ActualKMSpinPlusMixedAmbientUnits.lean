import D5GeoKMUniversalSixthActualReciprocalMaps
import D5GeoKMUniversalSixthActualElimination

/-! The original sixth-side parameter H is already a unit on the
actual common U/V ambient, and both reciprocal coordinates multiply
to one there, before any wall or curve relation. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
universe u
variable (K : Type u) [Field K]

theorem actualKMSpinPlusMixedAmbient_reciprocal :
    exactOldUBaseToVDenseU K (oldUV K) * exactOldVDenseU_U K = 1 := by
  have h := congrArg (fun x => exactSixthVToOldVDenseU K x) (universalSixth_V_mul_reciprocal K)
  simpa only [map_mul, map_one, exactSixthVToOldVDenseU_base, exactSixthVToOldVDenseU_reciprocal] using h

theorem actualKMSpinPlusMixedAmbient_H :
    exactOldUBaseToVDenseU K (oldUH K) =
      1 + (exactOldUBaseToVDenseU K (oldUV K)) ^ 2 * exactOldVDenseU_Z K := by
  simp only [oldUH, map_add, map_one, map_mul, map_pow, exactOldUBaseToVDenseU_Z]

variable [CharZero K]

theorem actualKMSpinPlusMixedAmbient_H_isUnit :
    IsUnit (exactOldUBaseToVDenseU K (oldUH K)) := by
  have ht : IsUnit (oldUBasePuHRead K (oldUPu K * oldUH K)) :=
    IsLocalization.Away.algebraMap_isUnit (S := OldUBasePuH K) (oldUPu K * oldUH K)
  have ht' : IsUnit (oldUBasePuHRead K (oldUPu K) * oldUBasePuHRead K (oldUH K)) := by
    simpa only [map_mul] using ht
  have hH : IsUnit (oldUBasePuHRead K (oldUH K)) := (IsUnit.mul_iff.mp ht').2
  have hH' : IsUnit (oldUBaseToPu K (oldUH K)) := by
    have hread : IsUnit ((oldUPuEliminationEquiv K).symm (oldUBasePuHRead K (oldUH K))) :=
      IsUnit.map (oldUPuEliminationEquiv K).symm.toRingHom hH
    have hh : (oldUPuEliminationEquiv K).symm (oldUBasePuHRead K (oldUH K)) = oldUBaseToPu K (oldUH K) := by
      rw [← oldUPuElimination_read, RingEquiv.symm_apply_apply]
    exact hh ▸ hread
  have hV : IsUnit (universalSixthBaseRead K (oldUH K)) := IsUnit.map (oldUPrincipalVRead K) hH'
  rw [← exactSixthVToOldVDenseU_base]
  exact IsUnit.map (exactSixthVToOldVDenseU K) hV

#print axioms actualKMSpinPlusMixedAmbient_reciprocal
#print axioms actualKMSpinPlusMixedAmbient_H
#print axioms actualKMSpinPlusMixedAmbient_H_isUnit
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
