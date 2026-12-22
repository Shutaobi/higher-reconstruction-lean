import HROriginalKMPrincipalRingScheme
import D5GeoKMUniversalOriginalRawSameSideResidualPrincipal
import D5GeoKMUniversalOriginalRawResidualFirstRatioGraphCut

/-! True native open immersions of the original before-wire graph.
The same-side residual leg does NOT invert the first ratio. Only
the additional genuine cross-first-chart leg inverts that coordinate. -/

open AlgebraicGeometry CategoryTheory
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMRawGraphPrincipalOpens

open HROriginalKMPrincipalRingScheme RawProjectiveMixedSwitch
universe u
variable (K : Type u) [Field K] [CharZero K]
variable (s : Bool) (f : Fin 4 → Bool) (J : Finset (Fin 4))

local instance originalWholeRawRing : CommRing (FirstOriginalReciprocalRawFour K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := FirstUProduct K)

abbrev originalRawFrameRing : Type u :=
  ActualGraphCut.Cut (A := FirstOriginalReciprocalRawFour K) (S := OldVDenseU K) (wholeRawSameSideBaseDense K s f)

def rawSameSideDen : originalRawFrameRing K s f :=
  ActualGraphCut.cutRead (wholeRawSameSideBaseDense K s f) (denominator (FirstUProduct K) J)

def rawSameSideFstRing : originalRawFrameRing K s f →+* WholeRawSameSideCut K s f J :=
  (wholeRawSameSideCutPrincipalEquiv K s f J).symm.toRingHom.comp
    (algebraMap (originalRawFrameRing K s f) (Localization.Away (rawSameSideDen K s f J)))

theorem rawSameSideFstRing_mk (x : FirstOriginalReciprocalRawFour K) :
    rawSameSideFstRing K s f J (ActualGraphCut.cutRead (wholeRawSameSideBaseDense K s f) x) =
      ActualGraphCut.cutRead (wholeRawSameSideDense K s f J) (openRead (FirstUProduct K) J x) := by
  change (wholeRawSameSideCutPrincipalEquiv K s f J).symm
    (algebraMap (originalRawFrameRing K s f) (Localization.Away (rawSameSideDen K s f J))
      (ActualGraphCut.cutRead (wholeRawSameSideBaseDense K s f) x)) = _
  apply (wholeRawSameSideCutPrincipalEquiv K s f J).injective
  rw [RingEquiv.apply_symm_apply]
  exact (wholeRawSameSideCutPrincipalEquiv_mk K s f J x).symm

def rawMixedFirstRatioDen : WholeRawSameSideCut K s f J :=
  ActualGraphCut.cutRead (wholeRawSameSideDense K s f J) (wholeRawResidualFirstRatioDen K J)

theorem rawSameSideFstOpen : IsOpenImmersion (exactSpecMap (rawSameSideFstRing K s f J)) :=
  exactSpec_principalOpen (rawSameSideFstRing K s f J) (rawSameSideDen K s f J)
    (wholeRawSameSideCutPrincipalEquiv K s f J).symm rfl

theorem rawSameSideFstRange :
    Set.range (exactSpecMap (rawSameSideFstRing K s f J)).base =
      (↑(PrimeSpectrum.basicOpen (rawSameSideDen K s f J)) : Set (PrimeSpectrum (originalRawFrameRing K s f))) :=
  exactSpec_principalRange (rawSameSideFstRing K s f J) (rawSameSideDen K s f J)
    (wholeRawSameSideCutPrincipalEquiv K s f J).symm rfl

theorem rawMixedToSameOpen : IsOpenImmersion (exactSpecMap (wholeRawSameSideCutFirstRatioRestriction K s f J)) :=
  exactSpec_principalOpen _ _ (wholeRawSameSideCutFirstRatioEquiv K s f J) rfl

theorem rawMixedToSameRange :
    Set.range (exactSpecMap (wholeRawSameSideCutFirstRatioRestriction K s f J)).base =
      (↑(PrimeSpectrum.basicOpen (rawMixedFirstRatioDen K s f J)) : Set (PrimeSpectrum (WholeRawSameSideCut K s f J))) :=
  exactSpec_principalRange _ _ (wholeRawSameSideCutFirstRatioEquiv K s f J) rfl

def rawWholeToMixedRing : originalRawFrameRing K s f →+* ActualRawProjectiveFrameCut K ⟨s, f⟩ J :=
  (wholeRawSameSideCutFirstRatioRestriction K s f J).comp (rawSameSideFstRing K s f J)

theorem rawWholeToMixedRing_mk (x : FirstOriginalReciprocalRawFour K) :
    rawWholeToMixedRing K s f J (ActualGraphCut.cutRead (wholeRawSameSideBaseDense K s f) x) =
      ActualGraphCut.cutRead (actualRawProjectiveFrameDense K ⟨s, f⟩ J)
        (actualRawResidualToFirstRatio K J (openRead (FirstUProduct K) J x)) := by
  change wholeRawSameSideCutFirstRatioRestriction K s f J
    (rawSameSideFstRing K s f J (ActualGraphCut.cutRead (wholeRawSameSideBaseDense K s f) x)) = _
  rw [rawSameSideFstRing_mk, wholeRawSameSideCutFirstRatioRestriction_mk]

theorem rawMixedToWholeOpen : IsOpenImmersion (exactSpecMap (rawWholeToMixedRing K s f J)) := by
  unfold rawWholeToMixedRing exactSpecMap
  rw [CommRingCat.ofHom_comp, Spec.map_comp]
  letI := rawMixedToSameOpen K s f J
  letI := rawSameSideFstOpen K s f J
  exact inferInstanceAs (IsOpenImmersion
    (exactSpecMap (wholeRawSameSideCutFirstRatioRestriction K s f J) ≫ exactSpecMap (rawSameSideFstRing K s f J)))

#print axioms rawSameSideFstRing_mk
#print axioms rawSameSideFstOpen
#print axioms rawSameSideFstRange
#print axioms rawMixedToSameOpen
#print axioms rawMixedToSameRange
#print axioms rawWholeToMixedRing_mk
#print axioms rawMixedToWholeOpen

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMRawGraphPrincipalOpens
