import HROriginalKMOriginalRawAmbientRefinement
import D5GeoKMUniversalOriginalRawMixedFrameParityCocycle

/-! The literal change of coordinates on the same raw ambient open.
On a same-first-side intersection, this is the original residual
reciprocal switch. If the original first coordinate is invertible,
it is the actual mixed flip.  The diagonal and the two compositions
are checked on exactly that ring; no other component is inverted. -/

open AlgebraicGeometry CategoryTheory
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMOriginalRawAmbientExactSwitch

open W4Universal UniversalResidual RawProjectiveMixedSwitch
open HROriginalKMPrincipalRingScheme HROriginalKMOriginalRawAmbientRefinement
universe u
variable (K : Type u) [Field K]

local instance exactSwitchFirstRing : CommRing (FirstRawProjectiveReciprocal K) :=
  inferInstanceAs (CommRing (Localization.Away (firstFullWireRatio K)))
local instance exactSwitchResidualRing (J : Finset (Fin 4)) : CommRing (WholeRawResidualAmbient K J) :=
  inferInstanceAs (CommRing (Local (FirstUProduct K) J))
local instance exactSwitchMixedRing (J : Finset (Fin 4)) : CommRing (ActualRawMixedFrameAmbient K J) :=
  inferInstanceAs (CommRing (Local (FirstRawProjectiveReciprocal K) J))

def rawAmbientExactSwitch (a b : RawOriginalProjectiveFrame) (J : Finset (Fin 4)) :
    (e : Bool) → rawAmbientExactSpec K J e ⟶ rawAmbientExactSpec K J e
  | false => exactSpecMap (partialSwitch (FirstUProduct K) J (originalVFrameDiff b.residual a.residual))
  | true => exactSpecMap (actualRawProjectiveFrameTransition K b a J)

private theorem rawAmbientEmptySlotSwitch (R : Type u) [CommRing R] (J : Finset (Fin 4)) :
    partialSwitch R J ∅ = RingHom.id (Local R J) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (denominator R J))
  apply MvPolynomial.ringHom_ext
  · intro x
    change partialSwitch R J ∅ (openRead R J (MvPolynomial.C x)) = openRead R J (MvPolynomial.C x)
    exact partialSwitch_C R J ∅ x
  · intro j
    change partialSwitch R J ∅ (coordinate R J j) = coordinate R J j
    simp [partialSwitch_coordinate]

private theorem diagonal_slots (f : Fin 4 → Bool) : originalVFrameDiff f f = ∅ := by
  ext j
  simp [originalVFrameDiff_mem]

theorem rawAmbientExactSwitch_diagonal (a : RawOriginalProjectiveFrame) (J : Finset (Fin 4)) (e : Bool) :
    rawAmbientExactSwitch K a a J e = 𝟙 _ := by
  cases e
  · change exactSpecMap (partialSwitch (FirstUProduct K) J (originalVFrameDiff a.residual a.residual)) = _
    rw [diagonal_slots, rawAmbientEmptySlotSwitch]
    exact Spec.map_id _
  · have hr : actualRawProjectiveFrameTransition K a a J = RingHom.id (ActualRawMixedFrameAmbient K J) := by
      unfold actualRawProjectiveFrameTransition mixedRawToggle coefficientToggle
      simp [diagonal_slots, rawAmbientEmptySlotSwitch]
    change exactSpecMap (actualRawProjectiveFrameTransition K a a J) = _
    rw [hr]
    exact Spec.map_id _

theorem rawAmbientExactSwitch_comp (a b c : RawOriginalProjectiveFrame) (J : Finset (Fin 4)) (e : Bool)
    (hba : originalVFrameDiff b.residual a.residual ⊆ J)
    (hcb : originalVFrameDiff c.residual b.residual ⊆ J) :
    rawAmbientExactSwitch K a b J e ≫ rawAmbientExactSwitch K b c J e = rawAmbientExactSwitch K a c J e := by
  cases e
  · let R := FirstUProduct K
    have h : (partialSwitch R J (originalVFrameDiff b.residual a.residual)).comp
        (partialSwitch R J (originalVFrameDiff c.residual b.residual)) =
        partialSwitch R J (originalVFrameDiff c.residual a.residual) :=
      (partialSwitch_xor R J (originalVFrameDiff c.residual b.residual)
        (originalVFrameDiff b.residual a.residual) hcb).trans
        (congrArg (partialSwitch R J) (originalVFrameDiff_xor c.residual b.residual a.residual))
    change exactSpecMap (partialSwitch R J (originalVFrameDiff b.residual a.residual)) ≫
      exactSpecMap (partialSwitch R J (originalVFrameDiff c.residual b.residual)) =
      exactSpecMap (partialSwitch R J (originalVFrameDiff c.residual a.residual))
    simp only [exactSpecMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp, h]
  · change exactSpecMap (actualRawProjectiveFrameTransition K b a J) ≫
      exactSpecMap (actualRawProjectiveFrameTransition K c b J) =
      exactSpecMap (actualRawProjectiveFrameTransition K c a J)
    simp only [exactSpecMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
      actualRawProjectiveFrame_cocycle K c b a J hcb hba]

#print axioms rawAmbientExactSwitch_diagonal
#print axioms rawAmbientExactSwitch_comp

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMOriginalRawAmbientExactSwitch
