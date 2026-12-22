import D5ActualKMSpinPlusWallUOriginalAmbientPushout
import D5ActualKMSpinPlusMixedAmbientUnits

/-! The U frame is normalized by the inverse of the genuine original
H on the actual U sixth chart, before taking the curve quotient. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
universe u
variable (K : Type u) [Field K] [CharZero K]

theorem actualKMSpinPlusWallUOriginal_H_isUnit :
    IsUnit (oldUBaseToPu K (oldUH K)) := by
  have ht : IsUnit (oldUBasePuHRead K (oldUPu K * oldUH K)) :=
    IsLocalization.Away.algebraMap_isUnit (S := OldUBasePuH K) (oldUPu K * oldUH K)
  have ht' : IsUnit (oldUBasePuHRead K (oldUPu K) * oldUBasePuHRead K (oldUH K)) := by
    simpa only [map_mul] using ht
  have hH : IsUnit (oldUBasePuHRead K (oldUH K)) := (IsUnit.mul_iff.mp ht').2
  have hread : IsUnit ((oldUPuEliminationEquiv K).symm (oldUBasePuHRead K (oldUH K))) :=
    IsUnit.map (oldUPuEliminationEquiv K).symm.toRingHom hH
  have hh : (oldUPuEliminationEquiv K).symm (oldUBasePuHRead K (oldUH K)) =
      oldUBaseToPu K (oldUH K) := by
    rw [← oldUPuElimination_read, RingEquiv.symm_apply_apply]
  exact hh ▸ hread

def actualKMSpinPlusWallUAmbientH : ActualKMSpinPlusWallUAmbientOpen K :=
  actualKMSpinPlusWallUOriginalToAmbient K (oldUBaseToPu K (oldUH K))

theorem actualKMSpinPlusWallUAmbientH_isUnit : IsUnit (actualKMSpinPlusWallUAmbientH K) :=
  IsUnit.map (actualKMSpinPlusWallUOriginalToAmbient K) (actualKMSpinPlusWallUOriginal_H_isUnit K)

def actualKMSpinPlusWallUAmbientHInverse : ActualKMSpinPlusWallUAmbientOpen K :=
  ↑((actualKMSpinPlusWallUAmbientH_isUnit K).unit⁻¹)

theorem actualKMSpinPlusWallUAmbientHInverse_mul :
    actualKMSpinPlusWallUAmbientHInverse K * actualKMSpinPlusWallUAmbientH K = 1 := by
  let h := actualKMSpinPlusWallUAmbientH_isUnit K
  simpa only [h.unit_spec] using h.unit.inv_val

#print axioms actualKMSpinPlusWallUOriginal_H_isUnit
#print axioms actualKMSpinPlusWallUAmbientHInverse_mul
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
