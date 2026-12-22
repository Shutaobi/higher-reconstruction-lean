import HROriginalKMRawGraphPrincipalOpens
import D5GeoKMUniversalOriginalRawFrameAffineClosureUniversal
import D5GeoKMUniversalOriginalRawResidualLargerGraph

/-! The same literal dense graph is preserved under all restrictions
of original raw frame kernel cuts, in both first orientations.
These are the exact maps into the old common function ring, not
just existence of some dense ring embeddings. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth

open RawProjectiveMixedSwitch UniversalResidual HROriginalKMRawGraphPrincipalOpens
universe u v w

private theorem oldDenseRead_natural {A : Type u} [CommRing A] {B : Type v} [CommRing B] {T : Type w} [CommRing T]
    (f : A →+* T) (g : B →+* T) (φ : A →+* B) (ψ : ActualGraphCut.Cut f →+* ActualGraphCut.Cut g)
    (hφ : g.comp φ = f)
    (hψ : ∀ x, ψ (ActualGraphCut.cutRead f x) = ActualGraphCut.cutRead g (φ x)) :
    g.kerLift.comp ψ = f.kerLift := by
  apply Ideal.Quotient.ringHom_ext
  apply RingHom.ext
  intro x
  change g.kerLift (ψ (ActualGraphCut.cutRead f x)) = f.kerLift (ActualGraphCut.cutRead f x)
  rw [hψ]
  change g.kerLift (Ideal.Quotient.mk (RingHom.ker g) (φ x)) = f.kerLift (Ideal.Quotient.mk (RingHom.ker f) x)
  rw [RingHom.kerLift_mk, RingHom.kerLift_mk]
  exact DFunLike.congr_fun hφ x

variable (K : Type u) [Field K] [CharZero K]

local instance rawWholeDenseNaturalAmbientRing : CommRing (FirstOriginalReciprocalRawFour K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := FirstUProduct K)

local instance rawWholeDenseNaturalCutRing (s : Bool) (f : Fin 4 → Bool) :
    CommRing (originalRawFrameRing K s f) :=
  Ideal.Quotient.commRing (RingHom.ker (wholeRawSameSideBaseDense K s f))

local instance rawSameSideDenseNaturalCutRing (s : Bool) (f : Fin 4 → Bool) (J : Finset (Fin 4)) :
    CommRing (WholeRawSameSideCut K s f J) :=
  Ideal.Quotient.commRing (RingHom.ker (wholeRawSameSideDense K s f J))

def rawWholeToOldCommonDenseRead (s : Bool) (f : Fin 4 → Bool) :
    originalRawFrameRing K s f →+* OldVDenseU K :=
  (wholeRawSameSideBaseDense K s f).kerLift

def rawSameSideToOldCommonDenseRead (s : Bool) (f : Fin 4 → Bool) (J : Finset (Fin 4)) :
    WholeRawSameSideCut K s f J →+* OldVDenseU K :=
  (wholeRawSameSideDense K s f J).kerLift

theorem originalRawSameSideDense_whole_restrict (s : Bool) (f : Fin 4 → Bool) (J : Finset (Fin 4)) :
    (rawSameSideToOldCommonDenseRead K s f J).comp (rawSameSideFstRing K s f J) =
      rawWholeToOldCommonDenseRead K s f := by
  apply Ideal.Quotient.ringHom_ext
  apply RingHom.ext
  intro a
  change rawSameSideToOldCommonDenseRead K s f J
      (rawSameSideFstRing K s f J (ActualGraphCut.cutRead (wholeRawSameSideBaseDense K s f) a)) =
    rawWholeToOldCommonDenseRead K s f (ActualGraphCut.cutRead (wholeRawSameSideBaseDense K s f) a)
  rw [rawSameSideFstRing_mk]
  change (wholeRawSameSideDense K s f J).kerLift
      (Ideal.Quotient.mk (RingHom.ker (wholeRawSameSideDense K s f J)) (openRead (FirstUProduct K) J a)) =
    (wholeRawSameSideBaseDense K s f).kerLift (Ideal.Quotient.mk (RingHom.ker (wholeRawSameSideBaseDense K s f)) a)
  rw [RingHom.kerLift_mk, RingHom.kerLift_mk]
  exact wholeRawSameSideDense_original K s f J a

theorem originalRawMixedDense_first_restrict (s : Bool) (f : Fin 4 → Bool) (J : Finset (Fin 4)) :
    (actualRawProjectiveFrameDense K ⟨s, f⟩ J).kerLift.comp (wholeRawSameSideCutFirstRatioRestriction K s f J) =
      (wholeRawSameSideDense K s f J).kerLift :=
  oldDenseRead_natural (wholeRawSameSideDense K s f J) (actualRawProjectiveFrameDense K ⟨s, f⟩ J)
    (actualRawResidualToFirstRatio K J) (wholeRawSameSideCutFirstRatioRestriction K s f J)
    (actualRawResidualToFirstRatio_same_dense K s f J) (wholeRawSameSideCutFirstRatioRestriction_mk K s f J)

theorem originalRawSameSideDense_transition (s : Bool) (f g : Fin 4 → Bool) (J : Finset (Fin 4))
    (h : originalVFrameDiff f g ⊆ J) :
    (wholeRawSameSideDense K s g J).kerLift.comp (wholeRawSameSideCutTransition K s f g J h).toRingHom =
      (wholeRawSameSideDense K s f J).kerLift :=
  oldDenseRead_natural (wholeRawSameSideDense K s f J) (wholeRawSameSideDense K s g J)
    (partialSwitch (FirstUProduct K) J (originalVFrameDiff f g)) (wholeRawSameSideCutTransition K s f g J h).toRingHom
    (wholeRawSameSideDense_same_switch K s f g J h) (wholeRawSameSideCutTransition_mk K s f g J h)

theorem originalRawMixedDense_transition (a b : RawOriginalProjectiveFrame) (J : Finset (Fin 4))
    (h : originalVFrameDiff a.residual b.residual ⊆ J) :
    (actualRawProjectiveFrameDense K b J).kerLift.comp (actualRawProjectiveFrameCutTransition K a b J h) =
      (actualRawProjectiveFrameDense K a J).kerLift :=
  oldDenseRead_natural (actualRawProjectiveFrameDense K a J) (actualRawProjectiveFrameDense K b J)
    (actualRawProjectiveFrameTransition K a b J) (actualRawProjectiveFrameCutTransition K a b J h)
    (actualRawProjectiveFrameTransition_same_dense K a b J h) (actualRawProjectiveFrameCutTransition_mk K a b J h)

theorem originalRawSameSideDense_larger (s : Bool) (f : Fin 4 → Bool) (J J' : Finset (Fin 4)) (h : J ⊆ J') :
    (wholeRawSameSideDense K s f J').kerLift.comp (wholeRawResidualLargerGraph K s f J J' h) =
      (wholeRawSameSideDense K s f J).kerLift :=
  oldDenseRead_natural (wholeRawSameSideDense K s f J) (wholeRawSameSideDense K s f J')
    (residualRefinement (FirstUProduct K) J J' h) (wholeRawResidualLargerGraph K s f J J' h)
    (wholeRawResidualLarger_same_dense K s f J J' h) (wholeRawResidualLargerGraph_mk K s f J J' h)

theorem originalRawMixedDense_larger (s : Bool) (f : Fin 4 → Bool) (J J' : Finset (Fin 4)) (h : J ⊆ J') :
    (actualRawProjectiveFrameDense K ⟨s, f⟩ J').kerLift.comp (mixedRawResidualLargerGraph K s f J J' h) =
      (actualRawProjectiveFrameDense K ⟨s, f⟩ J).kerLift :=
  oldDenseRead_natural (actualRawProjectiveFrameDense K ⟨s, f⟩ J) (actualRawProjectiveFrameDense K ⟨s, f⟩ J')
    (residualRefinement (FirstRawProjectiveReciprocal K) J J' h) (mixedRawResidualLargerGraph K s f J J' h)
    (mixedRawResidualLarger_same_dense K s f J J' h) (mixedRawResidualLargerGraph_mk K s f J J' h)

#print axioms originalRawSameSideDense_whole_restrict
#print axioms originalRawMixedDense_first_restrict
#print axioms originalRawSameSideDense_transition
#print axioms originalRawMixedDense_transition
#print axioms originalRawSameSideDense_larger
#print axioms originalRawMixedDense_larger

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
