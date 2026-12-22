import D5GeoKMRawProjectiveResidualRefinementPrincipal
import D5GeoKMUniversalOriginalRawSameSideResidualCut
import D5GeoKMUniversalOriginalRawMixedFrameActualQuotCocycle
import D5GeoKMRepresentedActualPrincipalGraphCut

/-! The larger J' restriction uses exactly the same dense graph
evaluation, in both the original whole side and its first-ratio
overlap. These are equalities of the actual original ring maps. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth

open RawProjectiveMixedSwitch
universe u
variable (K : Type u) [Field K] [CharZero K]

theorem wholeRawResidualLarger_same_dense (s : Bool) (f : Fin 4 → Bool)
    (J J' : Finset (Fin 4)) (h : J ⊆ J') :
    (wholeRawSameSideDense K s f J').comp (residualRefinement (FirstUProduct K) J J' h) =
      wholeRawSameSideDense K s f J := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (denominator (FirstUProduct K) J))
  apply RingHom.ext
  intro x
  change wholeRawSameSideDense K s f J' (residualRefinement (FirstUProduct K) J J' h (openRead (FirstUProduct K) J x)) =
    wholeRawSameSideDense K s f J (openRead (FirstUProduct K) J x)
  rw [residualRefinement_read, wholeRawSameSideDense_original, wholeRawSameSideDense_original]

private theorem mixedRawResidualLarger_same_dense_u (f : Fin 4 → Bool)
    (J J' : Finset (Fin 4)) (h : J ⊆ J') :
    (actualRawMixedUFrameDense K f J').comp (residualRefinement (FirstRawProjectiveReciprocal K) J J' h) =
      actualRawMixedUFrameDense K f J := by
  let R := FirstRawProjectiveReciprocal K
  apply IsLocalization.ringHom_ext (Submonoid.powers (denominator R J))
  apply RingHom.ext
  intro x
  change actualRawMixedUFrameDense K f J' (residualRefinement R J J' h (openRead R J x)) =
    actualRawMixedUFrameDense K f J (openRead R J x)
  rw [residualRefinement_read, actualRawMixedUFrameDense_original, actualRawMixedUFrameDense_original]

private theorem mixedRawResidualLarger_same_dense_v (f : Fin 4 → Bool)
    (J J' : Finset (Fin 4)) (h : J ⊆ J') :
    (actualRawMixedVFrameDense K f J').comp (residualRefinement (FirstRawProjectiveReciprocal K) J J' h) =
      actualRawMixedVFrameDense K f J := by
  let R := FirstRawProjectiveReciprocal K
  apply IsLocalization.ringHom_ext (Submonoid.powers (denominator R J))
  apply RingHom.ext
  intro x
  change actualRawMixedVFrameDense K f J' (residualRefinement R J J' h (openRead R J x)) =
    actualRawMixedVFrameDense K f J (openRead R J x)
  rw [residualRefinement_read, actualRawMixedVFrameDense_original, actualRawMixedVFrameDense_original]

theorem mixedRawResidualLarger_same_dense (s : Bool) (f : Fin 4 → Bool)
    (J J' : Finset (Fin 4)) (h : J ⊆ J') :
    (actualRawProjectiveFrameDense K ⟨s, f⟩ J').comp (residualRefinement (FirstRawProjectiveReciprocal K) J J' h) =
      actualRawProjectiveFrameDense K ⟨s, f⟩ J := by
  cases s
  · rw [actualRawProjectiveFrameDense_literal_u, actualRawProjectiveFrameDense_literal_u]
    exact mixedRawResidualLarger_same_dense_u K f J J' h
  · rw [actualRawProjectiveFrameDense_literal_v, actualRawProjectiveFrameDense_literal_v]
    exact mixedRawResidualLarger_same_dense_v K f J J' h

#print axioms wholeRawResidualLarger_same_dense
#print axioms mixedRawResidualLarger_same_dense

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
