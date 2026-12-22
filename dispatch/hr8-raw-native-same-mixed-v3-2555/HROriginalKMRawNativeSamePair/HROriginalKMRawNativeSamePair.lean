import D5GeoKMUniversalOriginalRawGraphDenseReadNaturality
import D5GeoKMUniversalOriginalRawGraphSurfaceTransition

/-! The actual whole raw same-first-side frame intersection, with
both native open legs and the original same dense and Surface reads.
No first ratio is inverted merely to compare two residual frames. -/

open AlgebraicGeometry CategoryTheory
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMRawNativeSamePair

open HROriginalKMPrincipalRingScheme HROriginalKMRawGraphPrincipalOpens
open HROriginalWireBase RawProjectiveMixedSwitch UniversalResidual
universe u
variable (K : Type u) [Field K] [CharZero K]
variable (s : Bool) (f g : Fin 4 → Bool) (J : Finset (Fin 4))

local instance fixedOriginalRawAmbientRing : CommRing (FirstOriginalReciprocalRawFour K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := FirstUProduct K)

local instance fixedOriginalRawWholeRing (side : Bool) (frame : Fin 4 → Bool) :
    CommRing (OriginalRawFrameClosureRing K side frame) :=
  Ideal.Quotient.commRing (RingHom.ker (wholeRawSameSideBaseDense K side frame))


abbrev RawSamePairScheme : Scheme.{u} := Spec (CommRingCat.of (WholeRawSameSideCut K s f J))

def rawSamePairLeft : RawSamePairScheme K s f J ⟶ originalRawFrameClosureSpec K s f :=
  exactSpecMap (rawSameSideFstRing K s f J)

def rawSamePairChange (h : originalVFrameDiff g f ⊆ J) : RawSamePairScheme K s f J ≅ RawSamePairScheme K s g J :=
  exactSpecRingEquiv (wholeRawSameSideCutTransition K s g f J h)

def rawSamePairRight (h : originalVFrameDiff g f ⊆ J) :
    RawSamePairScheme K s f J ⟶ originalRawFrameClosureSpec K s g :=
  (rawSamePairChange K s f g J h).hom ≫ rawSamePairLeft K s g J

theorem rawSamePairLeft_open : IsOpenImmersion (rawSamePairLeft K s f J) :=
  rawSameSideFstOpen K s f J

theorem rawSamePairRight_open (h : originalVFrameDiff g f ⊆ J) : IsOpenImmersion (rawSamePairRight K s f g J h) := by
  unfold rawSamePairRight
  letI := rawSamePairLeft_open K s g J
  infer_instance

def rawSamePairDenseRing : WholeRawSameSideCut K s f J →+* OldVDenseU K :=
  (wholeRawSameSideDense K s f J).kerLift

theorem rawSamePairDenseRing_injective : Function.Injective (rawSamePairDenseRing K s f J) :=
  RingHom.kerLift_injective (wholeRawSameSideDense K s f J)

def rawSamePairDense : Spec (CommRingCat.of (OldVDenseU K)) ⟶ RawSamePairScheme K s f J :=
  exactSpecMap (rawSamePairDenseRing K s f J)

theorem rawSamePairDense_left :
    rawSamePairDense K s f J ≫ rawSamePairLeft K s f J = originalRawFrameDenseToClosure K s f := by
  simp only [rawSamePairDense, rawSamePairDenseRing, rawSamePairLeft, exactSpecMap,
    originalRawFrameDenseToClosure, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  exact congrArg (fun q : originalRawFrameRing K s f →+* OldVDenseU K => Spec.map (CommRingCat.ofHom q))
    (originalRawSameSideDense_whole_restrict K s f J)

theorem rawSamePairDense_right (h : originalVFrameDiff g f ⊆ J) :
    rawSamePairDense K s f J ≫ rawSamePairRight K s f g J h = originalRawFrameDenseToClosure K s g := by
  have hc : rawSamePairDense K s f J ≫ (rawSamePairChange K s f g J h).hom = rawSamePairDense K s g J := by
    change exactSpecMap (rawSamePairDenseRing K s f J) ≫
      exactSpecMap (wholeRawSameSideCutTransition K s g f J h).toRingHom =
        exactSpecMap (rawSamePairDenseRing K s g J)
    simp only [rawSamePairDenseRing, exactSpecMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
      originalRawSameSideDense_transition]
  rw [rawSamePairRight, ← Category.assoc, hc, rawSamePairDense_left]

theorem rawSamePairSurface_left :
    rawSamePairLeft K s f J ≫ exactSpecMap (originalWholeRawGraphSurfaceRead K s f) =
      exactSpecMap (originalSameSideGraphSurfaceRead K s f J) := by
  simp only [rawSamePairLeft, exactSpecMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp, originalWholeRawGraphSurfaceRead_restrict]

theorem rawSamePairSurface_right (h : originalVFrameDiff g f ⊆ J) :
    rawSamePairRight K s f g J h ≫ exactSpecMap (originalWholeRawGraphSurfaceRead K s g) =
      exactSpecMap (originalSameSideGraphSurfaceRead K s f J) := by
  rw [rawSamePairRight, Category.assoc, rawSamePairSurface_left]
  change exactSpecMap (wholeRawSameSideCutTransition K s g f J h).toRingHom ≫
    exactSpecMap (originalSameSideGraphSurfaceRead K s g J) = _
  simp only [exactSpecMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp, originalSameSideGraphSurfaceRead_transition]

#print axioms rawSamePairLeft_open
#print axioms rawSamePairRight_open
#print axioms rawSamePairDenseRing_injective
#print axioms rawSamePairDense_left
#print axioms rawSamePairDense_right
#print axioms rawSamePairSurface_left
#print axioms rawSamePairSurface_right

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMRawNativeSamePair
