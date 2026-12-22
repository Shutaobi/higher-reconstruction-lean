import HROriginalKMOriginalRawAmbientExactSwitch
import D5GeoKMRawProjectiveResidualRefinementMixed

/-! The actual raw ambient change of frame restricts along the same
original larger residual localization. Passing from a pair to a
triple may first invert the coefficient, but a pair which had not
inverted it must preserve that coefficient, not apply its inverse. -/

open AlgebraicGeometry CategoryTheory
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMOriginalRawAmbientSwitchRefinement

open W4Universal UniversalResidual RawProjectiveMixedSwitch HROriginalKMPrincipalRingScheme
open HROriginalKMOriginalRawAmbientOpenRanges HROriginalKMOriginalRawAmbientRefinement
open HROriginalKMOriginalRawAmbientExactSwitch
universe u
variable (K : Type u) [Field K]

local instance switchRefineFirstRing : CommRing (FirstRawProjectiveReciprocal K) :=
  inferInstanceAs (CommRing (Localization.Away (firstFullWireRatio K)))
local instance switchRefineResidualRing (J : Finset (Fin 4)) : CommRing (WholeRawResidualAmbient K J) :=
  inferInstanceAs (CommRing (Local (FirstUProduct K) J))
local instance switchRefineMixedRing (J : Finset (Fin 4)) : CommRing (ActualRawMixedFrameAmbient K J) :=
  inferInstanceAs (CommRing (Local (FirstRawProjectiveReciprocal K) J))

private theorem rawResidual_switch_refine (a b : RawOriginalProjectiveFrame) (J L : Finset (Fin 4))
    (h : J ⊆ L) (hs : originalVFrameDiff b.residual a.residual ⊆ J) :
    rawAmbientExactSwitch K a b L false ≫ rawAmbientResidualRefine K J L h =
      rawAmbientResidualRefine K J L h ≫ rawAmbientExactSwitch K a b J false := by
  change exactSpecMap (partialSwitch (FirstUProduct K) L (originalVFrameDiff b.residual a.residual)) ≫
      exactSpecMap (residualRefinement (FirstUProduct K) J L h) =
      exactSpecMap (residualRefinement (FirstUProduct K) J L h) ≫
        exactSpecMap (partialSwitch (FirstUProduct K) J (originalVFrameDiff b.residual a.residual))
  simp only [exactSpecMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    residualRefinement_switch (FirstUProduct K) J L (originalVFrameDiff b.residual a.residual) h hs]

private theorem rawMixed_switch_refine (a b : RawOriginalProjectiveFrame) (J L : Finset (Fin 4))
    (h : J ⊆ L) (hs : originalVFrameDiff b.residual a.residual ⊆ J) :
    rawAmbientExactSwitch K a b L true ≫ rawAmbientMixedRefine K J L h =
      rawAmbientMixedRefine K J L h ≫ rawAmbientExactSwitch K a b J true := by
  let R := FirstRawProjectiveReciprocal K
  have hr : (residualRefinement R J L h).comp (actualRawProjectiveFrameTransition K b a J) =
      (actualRawProjectiveFrameTransition K b a L).comp (residualRefinement R J L h) :=
    residualRefinement_mixedToggle R (firstRawProjectiveFlip K) J L
      (originalVFrameDiff b.residual a.residual) h hs (decide (b.firstV ≠ a.firstV))
  change exactSpecMap (actualRawProjectiveFrameTransition K b a L) ≫
      exactSpecMap (residualRefinement R J L h) =
      exactSpecMap (residualRefinement R J L h) ≫ exactSpecMap (actualRawProjectiveFrameTransition K b a J)
  simp only [exactSpecMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hr]

private theorem rawSwitch_first_restrict (a b : RawOriginalProjectiveFrame) (J : Finset (Fin 4))
    (hs : originalVFrameDiff b.residual a.residual ⊆ J) (he : b.firstV = a.firstV) :
    rawAmbientExactSwitch K a b J true ≫ rawAmbientMixedToResidual K J =
      rawAmbientMixedToResidual K J ≫ rawAmbientExactSwitch K a b J false := by
  have hb : actualRawProjectiveFrameTransition K b a J =
    actualRawMixedResidual K J (originalVFrameDiff b.residual a.residual) := by
    unfold actualRawProjectiveFrameTransition mixedRawToggle coefficientToggle actualRawMixedResidual
    simp [he]
  change exactSpecMap (actualRawProjectiveFrameTransition K b a J) ≫
    exactSpecMap (actualRawResidualToFirstRatio K J) =
    exactSpecMap (actualRawResidualToFirstRatio K J) ≫
      exactSpecMap (partialSwitch (FirstUProduct K) J (originalVFrameDiff b.residual a.residual))
  simp only [exactSpecMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hb,
    actualRawResidualToFirstRatio_switch K J (originalVFrameDiff b.residual a.residual) hs]

theorem rawAmbientExactSwitch_refines (a b : RawOriginalProjectiveFrame) (J L : Finset (Fin 4))
    (h : J ⊆ L) (hs : originalVFrameDiff b.residual a.residual ⊆ J) (e E : Bool)
    (he : e = true → E = true) (hfirst : b.firstV ≠ a.firstV → e = true) :
    rawAmbientExactSwitch K a b L E ≫ rawAmbientExactRefine K J L h e E he =
      rawAmbientExactRefine K J L h e E he ≫ rawAmbientExactSwitch K a b J e := by
  cases e
  · cases E
    · exact rawResidual_switch_refine K a b J L h hs
    · have hsame : b.firstV = a.firstV := by
        by_contra hne
        cases hfirst hne
      change rawAmbientExactSwitch K a b L true ≫ (rawAmbientMixedToResidual K L ≫ rawAmbientResidualRefine K J L h) =
        (rawAmbientMixedToResidual K L ≫ rawAmbientResidualRefine K J L h) ≫ rawAmbientExactSwitch K a b J false
      calc
        _ = (rawAmbientExactSwitch K a b L true ≫ rawAmbientMixedToResidual K L) ≫
            rawAmbientResidualRefine K J L h := (Category.assoc _ _ _).symm
        _ = (rawAmbientMixedToResidual K L ≫ rawAmbientExactSwitch K a b L false) ≫
            rawAmbientResidualRefine K J L h := by
          rw [rawSwitch_first_restrict K a b L (fun _ hj => h (hs hj)) hsame]
        _ = rawAmbientMixedToResidual K L ≫
            (rawAmbientExactSwitch K a b L false ≫ rawAmbientResidualRefine K J L h) := Category.assoc _ _ _
        _ = rawAmbientMixedToResidual K L ≫
            (rawAmbientResidualRefine K J L h ≫ rawAmbientExactSwitch K a b J false) := by
          rw [rawResidual_switch_refine K a b J L h hs]
        _ = _ := (Category.assoc _ _ _).symm
  · cases E
    · cases he rfl
    · exact rawMixed_switch_refine K a b J L h hs

#print axioms rawAmbientExactSwitch_refines

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMOriginalRawAmbientSwitchRefinement
