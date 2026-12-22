import D5GeoKMUniversalOriginalWholeRawVResidualNormalize

/-! Actual raw v and normalized v residual transports commute. Use
injectivity into the very same old dense ring to verify the entire
quotient-arrow square, not only monomials on a newly chosen graph. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth

open W4Universal UniversalResidual OriginalRatioAmbient RawProjectiveMixedSwitch
universe u
variable (K : Type u) [Field K] [CharZero K]

local instance exactRawVNormResidAmbientRing : CommRing (FirstOriginalReciprocalRawFour K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := FirstUProduct K)

private def normalizedVResidualToDense (f : Fin 4 → Bool) (J : Finset (Fin 4)) :
    OriginalVActualFrameLocalizedCut K f J →+* OldVDenseU K :=
  (exactOldVDenseURead K).comp (originalVActualFrameLocalizedRead K f J).kerLift

private theorem normalizedVResidualToDense_mk (f : Fin 4 → Bool) (J : Finset (Fin 4)) (x : AmbientOverlap K J) :
    normalizedVResidualToDense K f J (originalVActualFrameLocalizedCutMk K f J x) =
      exactOldVDenseURead K (originalVActualFrameLocalizedRead K f J x) := by
  change exactOldVDenseURead K
    ((originalVActualFrameLocalizedRead K f J).kerLift (Ideal.Quotient.mk (RingHom.ker (originalVActualFrameLocalizedRead K f J)) x)) = _
  rw [RingHom.kerLift_mk]

private theorem normalizedVResidualToDense_inj (f : Fin 4 → Bool) (J : Finset (Fin 4)) :
    Function.Injective (normalizedVResidualToDense K f J) :=
  (originalOldVDenseURead_injective K).comp (RingHom.kerLift_injective (originalVActualFrameLocalizedRead K f J))

theorem originalWholeRawVResidualNormalize_dense (f : Fin 4 → Bool) (J : Finset (Fin 4)) :
    (normalizedVResidualToDense K f J).comp (originalWholeRawVResidualNormalize K f J).toRingHom =
      (wholeRawSameSideDense K true f J).kerLift := by
  let R := FirstUProduct K
  apply Ideal.Quotient.ringHom_ext
  apply IsLocalization.ringHom_ext (Submonoid.powers (RawProjectiveMixedSwitch.denominator R J))
  apply RingHom.ext
  intro a
  change normalizedVResidualToDense K f J (originalWholeRawVResidualNormalize K f J
      (ActualGraphCut.cutRead (wholeRawSameSideDense K true f J) (openRead R J a))) =
    (wholeRawSameSideDense K true f J).kerLift
      (Ideal.Quotient.mk (RingHom.ker (wholeRawSameSideDense K true f J)) (openRead R J a))
  rw [originalWholeRawVResidualNormalize_read, normalizedVResidualToDense_mk,
    originalVActualFrameLocalizedRead_original, RingHom.kerLift_mk, wholeRawSameSideDense_original]
  exact DFunLike.congr_fun (firstVWholeRawDense_original_common K f) a

private theorem normalizedVResidualToDense_transition (f g : Fin 4 → Bool) (J : Finset (Fin 4))
    (h : originalVFrameDiff f g ⊆ J) :
    (normalizedVResidualToDense K g J).comp (originalVActualFrameLocalizedCutTransition K f g J h).toRingHom =
      normalizedVResidualToDense K f J := by
  apply Ideal.Quotient.ringHom_ext
  apply RingHom.ext
  intro x
  change normalizedVResidualToDense K g J
      (originalVActualFrameLocalizedCutTransition K f g J h (originalVActualFrameLocalizedCutMk K f J x)) =
    normalizedVResidualToDense K f J (originalVActualFrameLocalizedCutMk K f J x)
  rw [originalVActualFrameLocalizedCutTransition_mk, normalizedVResidualToDense_mk, normalizedVResidualToDense_mk]
  exact congrArg (exactOldVDenseURead K) (DFunLike.congr_fun (originalVActualFrameLocalizedRead_same_switch K f g J h) x)

private theorem wholeRawVResidual_kerLift_transition (f g : Fin 4 → Bool) (J : Finset (Fin 4))
    (h : originalVFrameDiff f g ⊆ J) :
    (wholeRawSameSideDense K true g J).kerLift.comp (wholeRawSameSideCutTransition K true f g J h).toRingHom =
      (wholeRawSameSideDense K true f J).kerLift := by
  apply Ideal.Quotient.ringHom_ext
  apply RingHom.ext
  intro x
  change (wholeRawSameSideDense K true g J).kerLift
      (wholeRawSameSideCutTransition K true f g J h (ActualGraphCut.cutRead (wholeRawSameSideDense K true f J) x)) =
    (wholeRawSameSideDense K true f J).kerLift (ActualGraphCut.cutRead (wholeRawSameSideDense K true f J) x)
  rw [wholeRawSameSideCutTransition_mk, ActualGraphCut.cutRead, RingHom.kerLift_mk, RingHom.kerLift_mk]
  exact DFunLike.congr_fun (wholeRawSameSideDense_same_switch K true f g J h) x

theorem originalWholeRawVResidualNormalize_transition (f g : Fin 4 → Bool) (J : Finset (Fin 4))
    (h : originalVFrameDiff f g ⊆ J) :
    (originalVActualFrameLocalizedCutTransition K f g J h).toRingHom.comp (originalWholeRawVResidualNormalize K f J).toRingHom =
      (originalWholeRawVResidualNormalize K g J).toRingHom.comp (wholeRawSameSideCutTransition K true f g J h).toRingHom := by
  apply RingHom.ext
  intro x
  apply normalizedVResidualToDense_inj K g J
  change normalizedVResidualToDense K g J
      (originalVActualFrameLocalizedCutTransition K f g J h (originalWholeRawVResidualNormalize K f J x)) =
    normalizedVResidualToDense K g J
      (originalWholeRawVResidualNormalize K g J (wholeRawSameSideCutTransition K true f g J h x))
  have h1 := DFunLike.congr_fun (normalizedVResidualToDense_transition K f g J h)
    (originalWholeRawVResidualNormalize K f J x)
  have h2 := DFunLike.congr_fun (originalWholeRawVResidualNormalize_dense K f J) x
  have h3 := DFunLike.congr_fun (wholeRawVResidual_kerLift_transition K f g J h) x
  have h4 := DFunLike.congr_fun (originalWholeRawVResidualNormalize_dense K g J)
    (wholeRawSameSideCutTransition K true f g J h x)
  exact h1.trans (h2.trans (h3.symm.trans h4.symm))

#print axioms originalWholeRawVResidualNormalize_dense
#print axioms originalWholeRawVResidualNormalize_transition

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
