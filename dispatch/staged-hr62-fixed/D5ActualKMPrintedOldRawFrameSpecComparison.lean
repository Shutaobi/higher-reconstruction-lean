import D5ActualKMPrintedOldAllRawFrameClosures
import HROriginalKMIndependentOldRawCartesian
import HROriginalKMPrincipalRingScheme

/-! Contravariant installation of each literal printed kernel quotient
over its original affine ambient chart. The Scheme iso reads the
same quotient arrow, not only the ring carrier. -/
open AlgebraicGeometry CategoryTheory
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMPrincipalRingScheme HROriginalKMIndependentOldRawAtlas
universe u
variable (K : Type u) [Field K] [CharZero K]

local instance printedOldRawSchemeAmbientRing : CommRing (FirstOriginalReciprocalRawFour K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := FirstUProduct K)
local instance printedOldRawSchemeNativeRing (s : Bool) (f : Fin 4 → Bool) :
    CommRing (OriginalRawFrameClosureRing K s f) :=
  Ideal.Quotient.commRing (RingHom.ker (wholeRawSameSideBaseDense K s f))

abbrev originalKMPrintedOldRawFrameSpec (a : OriginalPublishedFrameIndex) : Scheme.{u} :=
  Spec (CommRingCat.of (OriginalKMPrintedOldRawFrameClosure K a.1 a.2))

def originalKMPrintedOldRawFrameIntoAmbient (a : OriginalPublishedFrameIndex) :
    originalKMPrintedOldRawFrameSpec K a ⟶ Spec (CommRingCat.of (FirstOriginalReciprocalRawFour K)) :=
  exactSpecMap (Ideal.Quotient.mk (originalKMPrintedOldRawFrameIdeal K a.1 a.2))

def originalKMPrintedOldRawFrameSchemeIso (a : OriginalPublishedFrameIndex) :
    originalRawFrameClosureSpec K a.1 a.2 ≅ originalKMPrintedOldRawFrameSpec K a :=
  exactSpecRingEquiv (originalKMPrintedOldRawFrameClosureEquiv K a.1 a.2)

theorem originalKMPrintedOldRawFrameSchemeIso_ambient (a : OriginalPublishedFrameIndex) :
    (originalKMPrintedOldRawFrameSchemeIso K a).hom ≫ originalKMPrintedOldRawFrameIntoAmbient K a =
      originalRawFrameClosureInclusion K a.1 a.2 := by
  let e := originalKMPrintedOldRawFrameClosureEquiv K a.1 a.2
  let q := Ideal.Quotient.mk (originalKMPrintedOldRawFrameIdeal K a.1 a.2)
  let q' := ActualGraphCut.cutRead (wholeRawSameSideBaseDense K a.1 a.2)
  have h : e.toRingHom.comp q = q' :=
    RingHom.ext (originalKMPrintedOldRawFrameClosureEquiv_ambient K a.1 a.2)
  change exactSpecMap e.toRingHom ≫ exactSpecMap q = exactSpecMap q'
  simp only [exactSpecMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  exact congrArg
    (fun r : FirstOriginalReciprocalRawFour K →+* OriginalRawFrameClosureRing K a.1 a.2 =>
      Spec.map (CommRingCat.ofHom r)) h

#print axioms originalKMPrintedOldRawFrameSchemeIso
#print axioms originalKMPrintedOldRawFrameSchemeIso_ambient
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
