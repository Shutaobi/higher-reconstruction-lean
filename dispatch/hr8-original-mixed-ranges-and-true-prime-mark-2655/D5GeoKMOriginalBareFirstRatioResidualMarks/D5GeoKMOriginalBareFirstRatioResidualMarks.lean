import D5GeoKMUniversalOriginalRawWholeFramesFirstRatioTransition

/-! The bare original U/V reciprocal switch changes only its first
ratio. It preserves the literal product of any residual coordinates,
including empty product, before and on the actual whole graph cuts. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth

open scoped BigOperators
universe u
variable (K : Type u) [Field K]

local instance firstRatioResidualMarkAmbient : CommRing (FirstOriginalReciprocalRawFour K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := FirstUProduct K)
local instance firstRatioResidualMarkLocalAmbient : CommRing (OriginalRawWholeFirstRatioOpen K) :=
  inferInstanceAs (CommRing (Localization.Away (originalRawWholeFirstRatio K)))

abbrev originalBareFirstResidualProduct (J : Finset (Fin 4)) : FirstOriginalReciprocalRawFour K :=
  ∏ j ∈ J, MvPolynomial.X j

theorem originalBareFirstResidualProduct_fixed (J : Finset (Fin 4)) :
    originalRawWholeFirstRatioFlip K (originalRawWholeFirstRatioRead K (originalBareFirstResidualProduct K J)) =
      originalRawWholeFirstRatioRead K (originalBareFirstResidualProduct K J) := by
  apply (originalRawWholeFirstRatioPresentation K).injective
  rw [originalRawWholeFirstRatioFlip_presentation]
  simp only [originalRawWholeFirstRatioPresentation_read]
  change firstRawReciprocalFourFlip K (MvPolynomial.map (firstRawProjectiveRead K) (originalBareFirstResidualProduct K J)) =
    MvPolynomial.map (firstRawProjectiveRead K) (originalBareFirstResidualProduct K J)
  simp only [originalBareFirstResidualProduct, map_prod, MvPolynomial.map_X, firstRawReciprocalFourFlip_X]

variable [CharZero K]

theorem originalRawWholeFirstRatioTransition_residualProduct (f : Fin 4 → Bool) (J : Finset (Fin 4)) :
    originalRawWholeFirstRatioTransition K f
      (Ideal.Quotient.mk (RingHom.ker (originalRawUWholeFirstRatioDense K f))
        (originalRawWholeFirstRatioRead K (originalBareFirstResidualProduct K J))) =
    Ideal.Quotient.mk (RingHom.ker (originalRawVWholeFirstRatioDense K f))
      (originalRawWholeFirstRatioRead K (originalBareFirstResidualProduct K J)) := by
  rw [originalRawWholeFirstRatioTransition_mk, originalBareFirstResidualProduct_fixed]

#print axioms originalBareFirstResidualProduct_fixed
#print axioms originalRawWholeFirstRatioTransition_residualProduct

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
