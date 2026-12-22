import D5GeoKMUniversalOriginalRawResidualLargerGraph
import D5GeoKMUniversalOriginalRawResidualFirstRatioGraphCut

/-! The two real restrictions between original graph pieces (first
ratio, or larger prescribed set of residual slots) commute on the
same kernel cuts. All four legs are proved principal-open maps. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth

open RawProjectiveMixedSwitch
universe u
variable (K : Type u) [Field K]

theorem actualRawResidualLarger_first_ratio (J J' : Finset (Fin 4)) (h : J ⊆ J') :
    (actualRawResidualToFirstRatio K J').comp (residualRefinement (FirstUProduct K) J J' h) =
      (residualRefinement (FirstRawProjectiveReciprocal K) J J' h).comp (actualRawResidualToFirstRatio K J) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (denominator (FirstUProduct K) J))
  apply RingHom.ext
  intro x
  change actualRawResidualToFirstRatio K J' (residualRefinement (FirstUProduct K) J J' h (openRead (FirstUProduct K) J x)) =
    residualRefinement (FirstRawProjectiveReciprocal K) J J' h
      (actualRawResidualToFirstRatio K J (openRead (FirstUProduct K) J x))
  rw [residualRefinement_read, actualRawResidualToFirstRatio_read, actualRawResidualToFirstRatio_read, residualRefinement_read]

variable [CharZero K]

theorem actualRawResidualLargerGraph_first_ratio (s : Bool) (f : Fin 4 → Bool) (J J' : Finset (Fin 4)) (h : J ⊆ J') :
    (wholeRawSameSideCutFirstRatioRestriction K s f J').comp (wholeRawResidualLargerGraph K s f J J' h) =
      (mixedRawResidualLargerGraph K s f J J' h).comp (wholeRawSameSideCutFirstRatioRestriction K s f J) := by
  apply Ideal.Quotient.ringHom_ext
  apply RingHom.ext
  intro x
  change wholeRawSameSideCutFirstRatioRestriction K s f J'
      (wholeRawResidualLargerGraph K s f J J' h (ActualGraphCut.cutRead (wholeRawSameSideDense K s f J) x)) =
    mixedRawResidualLargerGraph K s f J J' h
      (wholeRawSameSideCutFirstRatioRestriction K s f J (ActualGraphCut.cutRead (wholeRawSameSideDense K s f J) x))
  rw [wholeRawResidualLargerGraph_mk, wholeRawSameSideCutFirstRatioRestriction_mk K s f J',
    wholeRawSameSideCutFirstRatioRestriction_mk K s f J, mixedRawResidualLargerGraph_mk]
  exact congrArg (ActualGraphCut.cutRead (actualRawProjectiveFrameDense K ⟨s, f⟩ J'))
    (DFunLike.congr_fun (actualRawResidualLarger_first_ratio K J J' h) x)

#print axioms actualRawResidualLarger_first_ratio
#print axioms actualRawResidualLargerGraph_first_ratio

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
