import HROriginalKMOriginalRawAmbientTransitionSquares

/-! On both literal kinds of before-wire overlap the graph-to-ambient
map pulls back from the other genuine frame as well. The right leg is
the actual reciprocal/projective transition followed by the other
principal open, not a newly chosen map with the same point range. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMOriginalRawAmbientOtherLeg

open W4Universal UniversalResidual RawProjectiveMixedSwitch HROriginalKMPrincipalRingScheme
open HROriginalKMRawNativeSamePair HROriginalKMRawNativeMixedPair
open HROriginalKMOriginalRawAmbientResidualPullback HROriginalKMOriginalRawAmbientMixedPullback
open HROriginalKMOriginalRawAmbientTransitionSquares
universe u
variable (K : Type u) [Field K]

local instance originalRawOtherFirstRing : CommRing (FirstRawProjectiveReciprocal K) :=
  inferInstanceAs (CommRing (Localization.Away (firstFullWireRatio K)))
local instance originalRawOtherResidual (J : Finset (Fin 4)) : CommRing (WholeRawResidualAmbient K J) :=
  inferInstanceAs (CommRing (Local (FirstUProduct K) J))
local instance originalRawOtherMixed (J : Finset (Fin 4)) : CommRing (ActualRawMixedFrameAmbient K J) :=
  inferInstanceAs (CommRing (Local (FirstRawProjectiveReciprocal K) J))

theorem originalRawResidualAmbientSwitch_iso (f g : Fin 4 → Bool) (J : Finset (Fin 4))
    (hgf : originalVFrameDiff g f ⊆ J) : IsIso (originalRawResidualAmbientSwitch K f g J) := by
  let F := partialSwitch (FirstUProduct K) J (originalVFrameDiff g f)
  have hi : F.comp F = RingHom.id (WholeRawResidualAmbient K J) :=
    partialSwitch_involutive (FirstUProduct K) J (originalVFrameDiff g f) hgf
  let e := RingEquiv.ofRingHom F F hi hi
  change IsIso (exactSpecRingEquiv e).hom
  infer_instance

theorem originalRawMixedAmbientSwitch_iso (s t : Bool) (f g : Fin 4 → Bool) (J : Finset (Fin 4))
    (hst : s ≠ t) (hgf : originalVFrameDiff g f ⊆ J) :
    IsIso (originalRawMixedAmbientSwitch K s t f g J) := by
  let e := actualRawMixedAmbientEquiv K J (originalVFrameDiff g f) hgf
  have he : e.toRingHom = actualRawProjectiveFrameTransition K ⟨t,g⟩ ⟨s,f⟩ J := by
    change (actualRawMixedAmbientEquiv K J (originalVFrameDiff g f) hgf).toRingHom = _
    rw [actualRawMixedAmbientEquiv_toRingHom, actualRawProjectiveFrameTransition, mixedRawToggle, coefficientToggle]
    simp [Ne.symm hst]
  change IsIso (exactSpecMap (actualRawProjectiveFrameTransition K ⟨t,g⟩ ⟨s,f⟩ J))
  rw [← he]
  change IsIso (exactSpecRingEquiv e).hom
  infer_instance

variable [CharZero K]

theorem originalRawSameGraph_other_ambient_pullback (s : Bool) (f g : Fin 4 → Bool) (J : Finset (Fin 4))
    (hgf : originalVFrameDiff g f ⊆ J) :
    IsPullback (rawSamePairRight K s f g J hgf) (originalRawResidualGraphToAmbient K s f J)
      (originalRawFrameClosureInclusion K s g)
      (originalRawResidualAmbientSwitch K f g J ≫ originalRawResidualAmbientIncl K J) := by
  letI := originalRawResidualAmbientSwitch_iso K f g J hgf
  have h : IsPullback (rawSamePairChange K s f g J hgf).hom (originalRawResidualGraphToAmbient K s f J)
      (originalRawResidualGraphToAmbient K s g J) (originalRawResidualAmbientSwitch K f g J) :=
    IsPullback.of_horiz_isIso ⟨originalRawSameGraph_reads_ambient_switch K s f g J hgf⟩
  exact h.paste_horiz (originalRawResidualGraph_ambient_pullback K s g J)

theorem originalRawMixedGraph_other_ambient_pullback (s t : Bool) (f g : Fin 4 → Bool) (J : Finset (Fin 4))
    (hst : s ≠ t) (hgf : originalVFrameDiff g f ⊆ J) :
    IsPullback (rawMixedPairRight K s t f g J hgf) (originalRawMixedGraphToAmbient K s f J)
      (originalRawFrameClosureInclusion K t g)
      (originalRawMixedAmbientSwitch K s t f g J ≫
        originalRawMixedAmbientToResidual K J ≫ originalRawResidualAmbientIncl K J) := by
  letI := originalRawMixedAmbientSwitch_iso K s t f g J hst hgf
  have h : IsPullback (rawMixedPairChange K s t f g J hgf).hom (originalRawMixedGraphToAmbient K s f J)
      (originalRawMixedGraphToAmbient K t g J) (originalRawMixedAmbientSwitch K s t f g J) :=
    IsPullback.of_horiz_isIso ⟨originalRawMixedGraph_reads_ambient_switch K s t f g J hgf⟩
  exact h.paste_horiz (originalRawMixedGraph_whole_ambient_pullback K t g J)

#print axioms originalRawResidualAmbientSwitch_iso
#print axioms originalRawMixedAmbientSwitch_iso
#print axioms originalRawSameGraph_other_ambient_pullback
#print axioms originalRawMixedGraph_other_ambient_pullback

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMOriginalRawAmbientOtherLeg
