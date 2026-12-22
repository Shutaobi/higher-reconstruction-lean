import D5GeoKMUniversalOriginalRawMixedFrameActualQuotCocycle

/-! The actual mixed graph quotient transition preserves the marked
first exceptional principal open: Pu reads as firstInv⁵ times Pv,
with firstInv an actual unit in the target quotient. This is the
literal marked polynomial for every original residual frame. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth

open UniversalResidual RawProjectiveMixedSwitch
universe u
variable (K : Type u) [Field K]

theorem actualRawProjectiveFrameTransition_uv (f g : Fin 4 → Bool) (J : Finset (Fin 4)) :
    actualRawProjectiveFrameTransition K ⟨false, f⟩ ⟨true, g⟩ J =
      (actualRawMixedFirst K J).comp (actualRawMixedResidual K J (originalVFrameDiff f g)) := rfl

variable [CharZero K]

theorem actualRawProjectiveFrameCutTransition_uv_Pu (f g : Fin 4 → Bool) (J : Finset (Fin 4))
    (h : originalVFrameDiff f g ⊆ J) :
    actualRawProjectiveFrameCutTransition K ⟨false, f⟩ ⟨true, g⟩ J h
      (ActualGraphCut.cutRead (actualRawProjectiveFrameDense K ⟨false, f⟩ J) (actualRawMixedPu K J)) =
        (ActualGraphCut.cutRead (actualRawProjectiveFrameDense K ⟨true, g⟩ J) (actualRawMixedInverseFirst K J)) ^ 5 *
          ActualGraphCut.cutRead (actualRawProjectiveFrameDense K ⟨true, g⟩ J) (actualRawMixedPv K J) := by
  rw [actualRawProjectiveFrameCutTransition_mk, actualRawProjectiveFrameTransition_uv]
  have he := actualRawMixedFirstResidual_Pu K J (originalVFrameDiff f g)
  rw [he, map_mul, map_pow]

theorem actualRawProjectiveFrameCut_uv_inverseFirst_isUnit (g : Fin 4 → Bool) (J : Finset (Fin 4)) :
    IsUnit (ActualGraphCut.cutRead (actualRawProjectiveFrameDense K ⟨true, g⟩ J) (actualRawMixedInverseFirst K J)) :=
  IsUnit.map (ActualGraphCut.cutRead (actualRawProjectiveFrameDense K ⟨true, g⟩ J))
    (actualRawMixedInverseFirst_isUnit K J)

#print axioms actualRawProjectiveFrameCutTransition_uv_Pu
#print axioms actualRawProjectiveFrameCut_uv_inverseFirst_isUnit

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
