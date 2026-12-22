import D5GeoKMUniversalOriginalRawResidualFirstRatioGraphCut

/-! The actual first ratio restriction square on graph cuts commutes
with any residual frame switch. The vertical legs are already proved
the literal same-side principal-open restrictions. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth

open UniversalResidual RawProjectiveMixedSwitch
universe u
variable (K : Type u) [Field K]

private theorem actualRawProjectiveSameSideTransition (s : Bool) (f g : Fin 4 → Bool) (J : Finset (Fin 4)) :
    actualRawProjectiveFrameTransition K ⟨s, f⟩ ⟨s, g⟩ J =
      actualRawMixedResidual K J (originalVFrameDiff f g) := by
  cases s
  · change (RingHom.id (ActualRawMixedFrameAmbient K J)).comp
      (actualRawMixedResidual K J (originalVFrameDiff f g)) = actualRawMixedResidual K J (originalVFrameDiff f g)
    exact RingHom.id_comp _
  · exact actualRawProjectiveFrameTransition_vv K f g J

variable [CharZero K]

theorem wholeRawSameSideCutFirstRatioRestriction_commute (s : Bool) (f g : Fin 4 → Bool) (J : Finset (Fin 4))
    (h : originalVFrameDiff f g ⊆ J) :
    (wholeRawSameSideCutFirstRatioRestriction K s g J).comp (wholeRawSameSideCutTransition K s f g J h).toRingHom =
      (actualRawProjectiveFrameCutTransition K ⟨s, f⟩ ⟨s, g⟩ J h).comp
        (wholeRawSameSideCutFirstRatioRestriction K s f J) := by
  apply Ideal.Quotient.ringHom_ext
  apply RingHom.ext
  intro x
  change wholeRawSameSideCutFirstRatioRestriction K s g J
      (wholeRawSameSideCutTransition K s f g J h (ActualGraphCut.cutRead (wholeRawSameSideDense K s f J) x)) =
    actualRawProjectiveFrameCutTransition K ⟨s, f⟩ ⟨s, g⟩ J h
      (wholeRawSameSideCutFirstRatioRestriction K s f J (ActualGraphCut.cutRead (wholeRawSameSideDense K s f J) x))
  rw [wholeRawSameSideCutTransition_mk K s f g J h, wholeRawSameSideCutFirstRatioRestriction_mk K s g J,
    wholeRawSameSideCutFirstRatioRestriction_mk K s f J, actualRawProjectiveFrameCutTransition_mk,
    actualRawProjectiveSameSideTransition]
  exact congrArg (ActualGraphCut.cutRead (actualRawProjectiveFrameDense K ⟨s, g⟩ J))
    (DFunLike.congr_fun (actualRawResidualToFirstRatio_switch K J (originalVFrameDiff f g) h) x)

#print axioms wholeRawSameSideCutFirstRatioRestriction_commute

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
