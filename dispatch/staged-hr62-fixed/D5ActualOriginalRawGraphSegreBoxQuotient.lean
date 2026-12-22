import D5ActualOriginalRawAmbientSegreBoxSurj
import D5ActualIndependentOldRawAmbientClosed

/-! The actual old graph cut in each standard Segre box is
the same original kernel quotient used by the independent old
Cartesian chart data. This composes the two literal ring reads. -/
open AlgebraicGeometry CategoryTheory
noncomputable section

namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalRawAmbientFiveFactor

open W4Universal HROriginalKMRawOriginalBaseOverlap
open HROriginalKMOriginalRawAmbientOpenRanges HROriginalKMOriginalRawAmbientDescriptors
open HROriginalKMRawOriginalCoversSix HROriginalKMOriginalRawGraphIntoAmbient

universe u
variable (K : Type u) [Field K] [CharZero K]

local instance rawSegreCutAmbient : CommRing (FirstOriginalReciprocalRawFour K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := FirstUProduct K)
local instance rawSegreCutDense : CommRing (OldVDenseU K) :=
  inferInstanceAs (CommRing (Localization.Away (gCoeff K (MvPolynomial.X none))))
local instance rawSegreCutQuotient (a : OriginalPublishedFrameIndex) :
    CommRing (OriginalRawFrameClosureRing K a.1 a.2) :=
  Ideal.Quotient.commRing (RingHom.ker (wholeRawSameSideBaseDense K a.1 a.2))

def originalRawSegreBoxSpec (a : RawOriginalProjectiveFrame) : Scheme.{u} :=
  Spec (CommRingCat.of (OriginalRawSegreBoxRing K a))

omit [CharZero K] in
def rawAmbientToOriginalSegreBox (a : RawOriginalProjectiveFrame) :
    rawAmbientAffineSpec K ⟶ originalRawSegreBoxSpec K a :=
  Spec.map (CommRingCat.ofHom (originalRawSegreBoxRead K a))

def originalRawGraphSegreBoxRead (a : OriginalPublishedFrameIndex) :
    OriginalRawSegreBoxRing K (asOriginalRawProjectiveFrame a) →+*
      OriginalRawFrameClosureRing K a.1 a.2 :=
  (ActualGraphCut.cutRead (wholeRawSameSideBaseDense K a.1 a.2)).comp
    (originalRawSegreBoxRead K (asOriginalRawProjectiveFrame a))

theorem originalRawGraphSegreBoxRead_surjective (a : OriginalPublishedFrameIndex) :
    Function.Surjective (originalRawGraphSegreBoxRead K a) :=
  Ideal.Quotient.mk_surjective.comp
    (originalRawSegreBoxRead_surjective K (asOriginalRawProjectiveFrame a))

theorem originalRawGraphToSegreBox_reads (a : OriginalPublishedFrameIndex) :
    originalRawFrameClosureInclusion K a.1 a.2 ≫
        rawAmbientToOriginalSegreBox K (asOriginalRawProjectiveFrame a) =
      Spec.map (CommRingCat.ofHom (originalRawGraphSegreBoxRead K a)) := by
  change Spec.map (CommRingCat.ofHom (ActualGraphCut.cutRead (wholeRawSameSideBaseDense K a.1 a.2))) ≫
      Spec.map (CommRingCat.ofHom (originalRawSegreBoxRead K (asOriginalRawProjectiveFrame a))) = _
  rw [originalRawGraphSegreBoxRead, CommRingCat.ofHom_comp, Spec.map_comp]

#print axioms originalRawGraphSegreBoxRead_surjective
#print axioms originalRawGraphToSegreBox_reads

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalRawAmbientFiveFactor
end
