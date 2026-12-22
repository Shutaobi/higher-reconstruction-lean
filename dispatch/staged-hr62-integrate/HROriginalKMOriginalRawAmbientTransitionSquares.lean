import HROriginalKMOriginalRawAmbientMixedPullback
import HROriginalKMRawNativeMixedPair

/-! The actual original graph transition lands over the *actual*
raw projective ambient transition on both kinds of overlap.
Whole same-side overlaps do not invert the first coefficient; on a
mixed overlap the original coefficient and residual flips are both
the prescribed ones. -/
open AlgebraicGeometry CategoryTheory
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMOriginalRawAmbientTransitionSquares

open W4Universal UniversalResidual RawProjectiveMixedSwitch HROriginalKMPrincipalRingScheme
open HROriginalKMRawNativeSamePair HROriginalKMRawNativeMixedPair
open HROriginalKMOriginalRawAmbientResidualPullback HROriginalKMOriginalRawAmbientMixedPullback
universe u
variable (K : Type u) [Field K] [CharZero K]

local instance exactAmbientTransitionWhole : CommRing (FirstOriginalReciprocalRawFour K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := FirstUProduct K)
local instance exactAmbientTransitionResidual (J : Finset (Fin 4)) : CommRing (WholeRawResidualAmbient K J) :=
  inferInstanceAs (CommRing (Localization.Away (denominator (FirstUProduct K) J)))
local instance exactAmbientTransitionReciprocal : CommRing (FirstRawProjectiveReciprocal K) :=
  inferInstanceAs (CommRing (Localization.Away (firstFullWireRatio K)))
local instance exactAmbientTransitionMixed (J : Finset (Fin 4)) : CommRing (ActualRawMixedFrameAmbient K J) :=
  inferInstanceAs (CommRing (Local (FirstRawProjectiveReciprocal K) J))
local instance exactAmbientTransitionDense : CommRing (OldVDenseU K) :=
  inferInstanceAs (CommRing (Localization.Away (gCoeff K (MvPolynomial.X none))))
local instance exactAmbientTransitionSameCut (s : Bool) (f : Fin 4 → Bool) (J : Finset (Fin 4)) :
    CommRing (WholeRawSameSideCut K s f J) :=
  Ideal.Quotient.commRing (RingHom.ker (wholeRawSameSideDense K s f J))
local instance exactAmbientTransitionMixedCut (s : Bool) (f : Fin 4 → Bool) (J : Finset (Fin 4)) :
    CommRing (ActualRawProjectiveFrameCut K ⟨s, f⟩ J) :=
  Ideal.Quotient.commRing (RingHom.ker (actualRawProjectiveFrameDense K ⟨s, f⟩ J))

def originalRawResidualAmbientSwitch (f g : Fin 4 → Bool) (J : Finset (Fin 4)) :
    originalRawResidualAmbientSpec K J ⟶ originalRawResidualAmbientSpec K J :=
  exactSpecMap (partialSwitch (FirstUProduct K) J (originalVFrameDiff g f))

def originalRawMixedAmbientSwitch (s t : Bool) (f g : Fin 4 → Bool) (J : Finset (Fin 4)) :
    originalRawMixedAmbientSpec K J ⟶ originalRawMixedAmbientSpec K J :=
  exactSpecMap (actualRawProjectiveFrameTransition K ⟨t, g⟩ ⟨s, f⟩ J)

theorem originalRawSameGraph_reads_ambient_switch (s : Bool) (f g : Fin 4 → Bool) (J : Finset (Fin 4))
    (hgf : originalVFrameDiff g f ⊆ J) :
    (rawSamePairChange K s f g J hgf).hom ≫ originalRawResidualGraphToAmbient K s g J =
      originalRawResidualGraphToAmbient K s f J ≫ originalRawResidualAmbientSwitch K f g J := by
  let T := wholeRawSameSideCutTransition K s g f J hgf
  let r := partialSwitch (FirstUProduct K) J (originalVFrameDiff g f)
  let q₁ := ActualGraphCut.cutRead (wholeRawSameSideDense K s f J)
  let q₂ := ActualGraphCut.cutRead (wholeRawSameSideDense K s g J)
  have h : T.toRingHom.comp q₂ = q₁.comp r :=
    RingHom.ext (wholeRawSameSideCutTransition_mk K s g f J hgf)
  change exactSpecMap T.toRingHom ≫ exactSpecMap q₂ =
    exactSpecMap q₁ ≫ exactSpecMap r
  simp only [exactSpecMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp, h]

theorem originalRawMixedGraph_reads_ambient_switch (s t : Bool) (f g : Fin 4 → Bool) (J : Finset (Fin 4))
    (hgf : originalVFrameDiff g f ⊆ J) :
    (rawMixedPairChange K s t f g J hgf).hom ≫ originalRawMixedGraphToAmbient K t g J =
      originalRawMixedGraphToAmbient K s f J ≫ originalRawMixedAmbientSwitch K s t f g J := by
  let a : RawOriginalProjectiveFrame := ⟨s, f⟩
  let b : RawOriginalProjectiveFrame := ⟨t, g⟩
  let T := actualRawProjectiveFrameCutEquiv K b a J hgf
  let r := actualRawProjectiveFrameTransition K b a J
  let q₁ := ActualGraphCut.cutRead (actualRawProjectiveFrameDense K a J)
  let q₂ := ActualGraphCut.cutRead (actualRawProjectiveFrameDense K b J)
  have h : T.toRingHom.comp q₂ = q₁.comp r := by
    change (actualRawProjectiveFrameCutEquiv K b a J hgf).toRingHom.comp q₂ = _
    rw [actualRawProjectiveFrameCutEquiv_toRingHom]
    exact RingHom.ext (actualRawProjectiveFrameCutTransition_mk K b a J hgf)
  change exactSpecMap T.toRingHom ≫ exactSpecMap q₂ = exactSpecMap q₁ ≫ exactSpecMap r
  simp only [exactSpecMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp, h]

#print axioms originalRawSameGraph_reads_ambient_switch
#print axioms originalRawMixedGraph_reads_ambient_switch

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMOriginalRawAmbientTransitionSquares
