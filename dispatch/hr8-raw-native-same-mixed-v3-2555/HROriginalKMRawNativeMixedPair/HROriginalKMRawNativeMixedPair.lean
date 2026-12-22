import HROriginalKMRawNativeSamePair
import D5GeoKMUniversalOriginalRawMixedFrameCutIso

/-! Native genuine first-reciprocal overlap of two original raw
frames. Both exact legs and their shared dense read use the same raw
projective polynomial data, including each marked residual switch. -/

open AlgebraicGeometry CategoryTheory
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMRawNativeMixedPair

open HROriginalKMPrincipalRingScheme HROriginalKMRawGraphPrincipalOpens HROriginalKMRawNativeSamePair
open HROriginalWireBase RawProjectiveMixedSwitch UniversalResidual
universe u
variable (K : Type u) [Field K] [CharZero K]
variable (s t : Bool) (f g : Fin 4 → Bool) (J : Finset (Fin 4))

local instance fixedOriginalRawAmbientRing : CommRing (FirstOriginalReciprocalRawFour K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := FirstUProduct K)

local instance fixedOriginalRawWholeRing (side : Bool) (frame : Fin 4 → Bool) :
    CommRing (OriginalRawFrameClosureRing K side frame) :=
  Ideal.Quotient.commRing (RingHom.ker (wholeRawSameSideBaseDense K side frame))


abbrev RawMixedPairScheme : Scheme.{u} := Spec (CommRingCat.of (ActualRawProjectiveFrameCut K ⟨s, f⟩ J))

def rawMixedPairLeft : RawMixedPairScheme K s f J ⟶ originalRawFrameClosureSpec K s f :=
  exactSpecMap (rawWholeToMixedRing K s f J)

def rawMixedPairChange (h : originalVFrameDiff g f ⊆ J) : RawMixedPairScheme K s f J ≅ RawMixedPairScheme K t g J :=
  exactSpecRingEquiv (actualRawProjectiveFrameCutEquiv K ⟨t, g⟩ ⟨s, f⟩ J h)

def rawMixedPairRight (h : originalVFrameDiff g f ⊆ J) :
    RawMixedPairScheme K s f J ⟶ originalRawFrameClosureSpec K t g :=
  (rawMixedPairChange K s t f g J h).hom ≫ rawMixedPairLeft K t g J

theorem rawMixedPairLeft_open : IsOpenImmersion (rawMixedPairLeft K s f J) :=
  rawMixedToWholeOpen K s f J

theorem rawMixedPairRight_open (h : originalVFrameDiff g f ⊆ J) : IsOpenImmersion (rawMixedPairRight K s t f g J h) := by
  unfold rawMixedPairRight
  letI := rawMixedPairLeft_open K t g J
  infer_instance

def rawMixedPairDenseRing : ActualRawProjectiveFrameCut K ⟨s, f⟩ J →+* OldVDenseU K :=
  (actualRawProjectiveFrameDense K ⟨s, f⟩ J).kerLift

theorem rawMixedPairDenseRing_injective : Function.Injective (rawMixedPairDenseRing K s f J) :=
  RingHom.kerLift_injective (actualRawProjectiveFrameDense K ⟨s, f⟩ J)

def rawMixedPairDense : Spec (CommRingCat.of (OldVDenseU K)) ⟶ RawMixedPairScheme K s f J :=
  exactSpecMap (rawMixedPairDenseRing K s f J)

theorem rawMixedPairDense_left :
    rawMixedPairDense K s f J ≫ rawMixedPairLeft K s f J = originalRawFrameDenseToClosure K s f := by
  have h : (rawMixedPairDenseRing K s f J).comp (rawWholeToMixedRing K s f J) =
      rawWholeToOldCommonDenseRead K s f := by
    unfold rawWholeToMixedRing rawMixedPairDenseRing
    rw [← RingHom.comp_assoc, originalRawMixedDense_first_restrict]
    exact originalRawSameSideDense_whole_restrict K s f J
  simp only [rawMixedPairDense, rawMixedPairLeft, exactSpecMap,
    originalRawFrameDenseToClosure, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  exact congrArg (fun q : originalRawFrameRing K s f →+* OldVDenseU K => Spec.map (CommRingCat.ofHom q)) h

theorem rawMixedPairDense_right (h : originalVFrameDiff g f ⊆ J) :
    rawMixedPairDense K s f J ≫ rawMixedPairRight K s t f g J h = originalRawFrameDenseToClosure K t g := by
  have hc : rawMixedPairDense K s f J ≫ (rawMixedPairChange K s t f g J h).hom = rawMixedPairDense K t g J := by
    change exactSpecMap (rawMixedPairDenseRing K s f J) ≫
      exactSpecMap (actualRawProjectiveFrameCutEquiv K ⟨t, g⟩ ⟨s, f⟩ J h).toRingHom =
        exactSpecMap (rawMixedPairDenseRing K t g J)
    simp only [rawMixedPairDenseRing, exactSpecMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
      actualRawProjectiveFrameCutEquiv_toRingHom, originalRawMixedDense_transition]
  rw [rawMixedPairRight, ← Category.assoc, hc, rawMixedPairDense_left]

theorem rawMixedPairSurface_left :
    rawMixedPairLeft K s f J ≫ exactSpecMap (originalWholeRawGraphSurfaceRead K s f) =
      exactSpecMap (originalMixedGraphSurfaceRead K s f J) := by
  simp only [rawMixedPairLeft, rawWholeToMixedRing, exactSpecMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    RingHom.comp_assoc, originalWholeRawGraphSurfaceRead_restrict, originalSameSideGraphSurfaceRead_restrict]

theorem rawMixedPairSurface_right (h : originalVFrameDiff g f ⊆ J) :
    rawMixedPairRight K s t f g J h ≫ exactSpecMap (originalWholeRawGraphSurfaceRead K t g) =
      exactSpecMap (originalMixedGraphSurfaceRead K s f J) := by
  rw [rawMixedPairRight, Category.assoc, rawMixedPairSurface_left]
  change exactSpecMap (actualRawProjectiveFrameCutEquiv K ⟨t, g⟩ ⟨s, f⟩ J h).toRingHom ≫
    exactSpecMap (originalMixedGraphSurfaceRead K t g J) = _
  simp only [exactSpecMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    actualRawProjectiveFrameCutEquiv_toRingHom, originalMixedGraphSurfaceRead_transition]

#print axioms rawMixedPairLeft_open
#print axioms rawMixedPairRight_open
#print axioms rawMixedPairDenseRing_injective
#print axioms rawMixedPairDense_left
#print axioms rawMixedPairDense_right
#print axioms rawMixedPairSurface_left
#print axioms rawMixedPairSurface_right

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMRawNativeMixedPair
