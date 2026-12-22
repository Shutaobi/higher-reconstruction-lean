import D5GeoKMUniversalOriginalRawMixedFrameAnchor

/-! The anchor read is the literal original u read in the u frame and
literal original v read in the v frame, not a new graph ideal.
These two small orientation checks do not prove the mixed cocycle. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth

open UniversalResidual RawProjectiveMixedSwitch
universe u

private theorem partialSwitch_empty (R : Type u) [CommRing R] (J : Finset (Fin 4)) :
    partialSwitch R J ∅ = RingHom.id (Local R J) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (denominator R J))
  apply MvPolynomial.ringHom_ext
  · intro a
    change partialSwitch R J ∅ (openRead R J (MvPolynomial.C a)) = openRead R J (MvPolynomial.C a)
    exact partialSwitch_C R J ∅ a
  · intro j
    change partialSwitch R J ∅ (coordinate R J j) = coordinate R J j
    rw [partialSwitch_coordinate, if_neg (Finset.notMem_empty j)]

variable (K : Type u) [Field K]

private theorem mixedResidual_self_id (f : Fin 4 → Bool) (J : Finset (Fin 4)) :
    actualRawMixedResidual K J (originalVFrameDiff f f) = RingHom.id (ActualRawMixedFrameAmbient K J) := by
  have he : originalVFrameDiff f f = ∅ := rawProjectiveVReference_diff_empty ⟨true, f⟩
  rw [he]
  exact partialSwitch_empty (FirstRawProjectiveReciprocal K) J

theorem actualRawProjectiveFrameTransition_uv_reference (f : Fin 4 → Bool) (J : Finset (Fin 4)) :
    actualRawProjectiveFrameTransition K ⟨false, f⟩ ⟨true, f⟩ J = actualRawMixedFirst K J := by
  change (actualRawMixedFirst K J).comp (actualRawMixedResidual K J (originalVFrameDiff f f)) =
    actualRawMixedFirst K J
  rw [mixedResidual_self_id]
  exact RingHom.comp_id _

theorem actualRawProjectiveFrameTransition_vv_reference (f : Fin 4 → Bool) (J : Finset (Fin 4)) :
    actualRawProjectiveFrameTransition K ⟨true, f⟩ ⟨true, f⟩ J = RingHom.id (ActualRawMixedFrameAmbient K J) :=
  (actualRawProjectiveFrameTransition_vv K f f J).trans (mixedResidual_self_id K f J)

variable [CharZero K]

theorem actualRawProjectiveFrameDense_literal_u (f : Fin 4 → Bool) (J : Finset (Fin 4)) :
    actualRawProjectiveFrameDense K ⟨false, f⟩ J = actualRawMixedUFrameDense K f J := by
  change (actualRawMixedVFrameDense K f J).comp (actualRawProjectiveFrameTransition K ⟨false, f⟩ ⟨true, f⟩ J) =
    actualRawMixedUFrameDense K f J
  rw [actualRawProjectiveFrameTransition_uv_reference]
  exact actualRawMixedFirst_same_dense_read K f J

theorem actualRawProjectiveFrameDense_literal_v (f : Fin 4 → Bool) (J : Finset (Fin 4)) :
    actualRawProjectiveFrameDense K ⟨true, f⟩ J = actualRawMixedVFrameDense K f J := by
  change (actualRawMixedVFrameDense K f J).comp (actualRawProjectiveFrameTransition K ⟨true, f⟩ ⟨true, f⟩ J) =
    actualRawMixedVFrameDense K f J
  rw [actualRawProjectiveFrameTransition_vv_reference]
  exact RingHom.comp_id _

#print axioms actualRawProjectiveFrameDense_literal_u
#print axioms actualRawProjectiveFrameDense_literal_v

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
