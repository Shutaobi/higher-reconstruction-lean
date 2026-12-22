import D5GeoKMUniversalOriginalRawResidualLargerGraph
import D5GeoKMUniversalOriginalRawResidualLargerAmbientRead

/-! Original quotient transitions on pair intersections restrict to
the very same transitions on every larger residual triple/multi
intersection, both with and without the first reciprocal open. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth

open UniversalResidual RawProjectiveMixedSwitch
universe u
variable (K : Type u) [Field K]

variable [CharZero K]

theorem wholeRawResidualLargerGraph_transition (s : Bool) (f g : Fin 4 → Bool)
    (J J' : Finset (Fin 4)) (h : J ⊆ J') (hL : originalVFrameDiff f g ⊆ J) :
    (wholeRawResidualLargerGraph K s g J J' h).comp (wholeRawSameSideCutTransition K s f g J hL).toRingHom =
      (wholeRawSameSideCutTransition K s f g J' (fun _ hj => h (hL hj))).toRingHom.comp
        (wholeRawResidualLargerGraph K s f J J' h) := by
  apply Ideal.Quotient.ringHom_ext
  apply RingHom.ext
  intro x
  change wholeRawResidualLargerGraph K s g J J' h
      (wholeRawSameSideCutTransition K s f g J hL (ActualGraphCut.cutRead (wholeRawSameSideDense K s f J) x)) =
    wholeRawSameSideCutTransition K s f g J' (fun _ hj => h (hL hj))
      (wholeRawResidualLargerGraph K s f J J' h (ActualGraphCut.cutRead (wholeRawSameSideDense K s f J) x))
  rw [wholeRawSameSideCutTransition_mk K s f g J hL, wholeRawResidualLargerGraph_mk K s g J J' h,
    wholeRawResidualLargerGraph_mk K s f J J' h, wholeRawSameSideCutTransition_mk]
  exact congrArg (ActualGraphCut.cutRead (wholeRawSameSideDense K s g J'))
    (DFunLike.congr_fun (residualRefinement_switch (FirstUProduct K) J J' (originalVFrameDiff f g) h hL) x)

theorem mixedRawResidualLargerGraph_transition (s t : Bool) (f g : Fin 4 → Bool)
    (J J' : Finset (Fin 4)) (h : J ⊆ J') (hL : originalVFrameDiff f g ⊆ J) :
    (mixedRawResidualLargerGraph K t g J J' h).comp (actualRawProjectiveFrameCutTransition K ⟨s, f⟩ ⟨t, g⟩ J hL) =
      (actualRawProjectiveFrameCutTransition K ⟨s, f⟩ ⟨t, g⟩ J' (fun _ hj => h (hL hj))).comp
        (mixedRawResidualLargerGraph K s f J J' h) := by
  apply Ideal.Quotient.ringHom_ext
  apply RingHom.ext
  intro x
  change mixedRawResidualLargerGraph K t g J J' h
      (actualRawProjectiveFrameCutTransition K ⟨s, f⟩ ⟨t, g⟩ J hL
        (ActualGraphCut.cutRead (actualRawProjectiveFrameDense K ⟨s, f⟩ J) x)) =
    actualRawProjectiveFrameCutTransition K ⟨s, f⟩ ⟨t, g⟩ J' (fun _ hj => h (hL hj))
      (mixedRawResidualLargerGraph K s f J J' h (ActualGraphCut.cutRead (actualRawProjectiveFrameDense K ⟨s, f⟩ J) x))
  rw [actualRawProjectiveFrameCutTransition_mk K ⟨s, f⟩ ⟨t, g⟩ J hL, mixedRawResidualLargerGraph_mk K t g J J' h,
    mixedRawResidualLargerGraph_mk K s f J J' h, actualRawProjectiveFrameCutTransition_mk]
  exact congrArg (ActualGraphCut.cutRead (actualRawProjectiveFrameDense K ⟨t, g⟩ J'))
    (DFunLike.congr_fun (actualRawResidualLarger_mixed_transition K ⟨s, f⟩ ⟨t, g⟩ J J' h hL) x)

#print axioms wholeRawResidualLargerGraph_transition
#print axioms mixedRawResidualLargerGraph_transition

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
