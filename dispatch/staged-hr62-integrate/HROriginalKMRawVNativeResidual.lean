import HROriginalKMRawGraphPrincipalOpens
import HROriginalKMRawVNativeLanding
import HROriginalKMSecondOriginalVFrameUnion
import D5GeoKMUniversalOriginalWholeRawVResidualNormalizeTransition

/-! The actual raw V principal inclusion and its frame change identify
with the exact normalized original V ones as native scheme arrows.
No first ratio is inverted in either pair. -/
open AlgebraicGeometry CategoryTheory
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMRawVNativeResidual

open W4Universal UniversalResidual OriginalRatioAmbient RawProjectiveMixedSwitch
open HROriginalKMPrincipalRingScheme HROriginalKMRawGraphPrincipalOpens HROriginalKMRawVNativeLanding
open OriginalRatioAmbient.HROriginalSecondOriginalVFrameLanding
open OriginalRatioAmbient.HROriginalSecondOriginalVFrameUnion
universe u
variable (K : Type u) [Field K] [CharZero K]

local instance originalRawVResidualAmbientRing : CommRing (FirstOriginalReciprocalRawFour K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := FirstUProduct K)

def originalVLocalizedCutToFrameRing (f : Fin 4 → Bool) (J : Finset (Fin 4)) :
    ActualOriginalVFrameCut K f →+* OriginalVActualFrameLocalizedCut K f J :=
  (originalVActualFrameLocalizedCutOwnEquiv K f J).symm.toRingHom.comp (originalFrameSlotRing K f J)

theorem originalVLocalizedCutToFrameRing_mk (f : Fin 4 → Bool) (J : Finset (Fin 4)) (a : Ambient K) :
    originalVLocalizedCutToFrameRing K f J (ActualGraphCut.cutRead (actualOriginalVFrameRead K f) a) =
      originalVActualFrameLocalizedCutMk K f J (ambientOpen K J a) := by
  let e := originalVActualFrameLocalizedCutOwnEquiv K f J
  apply e.injective
  change e (e.symm (originalFrameSlotRing K f J (ActualGraphCut.cutRead (actualOriginalVFrameRead K f) a))) = _
  rw [RingEquiv.apply_symm_apply]
  exact (originalVActualFrameLocalizedCutOwnEquiv_read K f J a).symm

theorem originalRawVResidualNative_left_ring (f : Fin 4 → Bool) (J : Finset (Fin 4)) :
    (originalWholeRawVResidualNormalize K f J).toRingHom.comp (rawSameSideFstRing K true f J) =
      (originalVLocalizedCutToFrameRing K f J).comp (originalWholeRawVNormalizedEquiv K f).toRingHom := by
  apply Ideal.Quotient.ringHom_ext
  apply RingHom.ext
  intro a
  change originalWholeRawVResidualNormalize K f J
      (rawSameSideFstRing K true f J (ActualGraphCut.cutRead (wholeRawSameSideBaseDense K true f) a)) =
    originalVLocalizedCutToFrameRing K f J (originalWholeRawVNormalizedEquiv K f
      (ActualGraphCut.cutRead (firstOriginalVFrameCommon_read K f) a))
  rw [rawSameSideFstRing_mk, originalWholeRawVResidualNormalize_read, originalWholeRawVNormalizedEquiv_mk,
    originalVLocalizedCutToFrameRing_mk]

def originalRawVResidualSpecIso (f : Fin 4 → Bool) (J : Finset (Fin 4)) :
    Spec (CommRingCat.of (WholeRawSameSideCut K true f J)) ≅
      Spec (CommRingCat.of (OriginalVActualFrameLocalizedCut K f J)) :=
  exactSpecRingEquiv (originalWholeRawVResidualNormalize K f J).symm

theorem originalRawVResidualNative_left (f : Fin 4 → Bool) (J : Finset (Fin 4)) :
    (originalRawVResidualSpecIso K f J).inv ≫ exactSpecMap (rawSameSideFstRing K true f J) =
      exactSpecMap (originalVLocalizedCutToFrameRing K f J) ≫ (originalRawVNormalizedSpecIso K f).inv := by
  change exactSpecMap ((originalWholeRawVResidualNormalize K f J).toRingHom) ≫
      exactSpecMap (rawSameSideFstRing K true f J) =
    exactSpecMap (originalVLocalizedCutToFrameRing K f J) ≫
      exactSpecMap ((originalWholeRawVNormalizedEquiv K f).toRingHom)
  simp only [exactSpecMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp, originalRawVResidualNative_left_ring]

theorem originalRawVResidualNative_change (f g : Fin 4 → Bool) (J : Finset (Fin 4))
    (h : originalVFrameDiff f g ⊆ J) :
    exactSpecMap (originalVActualFrameLocalizedCutTransition K f g J h).toRingHom ≫
        (originalRawVResidualSpecIso K f J).inv =
      (originalRawVResidualSpecIso K g J).inv ≫ exactSpecMap (wholeRawSameSideCutTransition K true f g J h).toRingHom := by
  change exactSpecMap (originalVActualFrameLocalizedCutTransition K f g J h).toRingHom ≫
      exactSpecMap (originalWholeRawVResidualNormalize K f J).toRingHom =
    exactSpecMap (originalWholeRawVResidualNormalize K g J).toRingHom ≫
      exactSpecMap (wholeRawSameSideCutTransition K true f g J h).toRingHom
  simp only [exactSpecMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    originalWholeRawVResidualNormalize_transition]

#print axioms originalVLocalizedCutToFrameRing_mk
#print axioms originalRawVResidualNative_left_ring
#print axioms originalRawVResidualNative_left
#print axioms originalRawVResidualNative_change

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMRawVNativeResidual
