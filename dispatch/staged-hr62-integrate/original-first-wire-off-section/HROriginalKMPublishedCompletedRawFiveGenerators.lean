import HROriginalKMPublishedOldRawFiveGenerators
import HROriginalKMFiniteGeneratorsPushout

/-! Exact same completed original graph chart ring, over the actual
Local.BaseRing c: the five ratios are still generators after the
specified affine-arc and adic-completion base changes. The proof works
over the actual iterated-pushout ring without assuming flatness. -/
open AlgebraicGeometry CategoryTheory
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalRawFiveGenerators
open W4Universal UniversalResidual RawProjectiveMixedSwitch
open HROriginalPublishedRawFrameCompletedSpec HROriginalKMRawAllExactPullbacks
open HROriginalKMOriginalArcChartCompletedRings HROriginalKMOriginalCompletedChartPushoutOverWire
open HROriginalKMFiniteGeneratorsPushout
open GenericDoubleRoot Weyl Singular
universe u
variable (K : Type u) [Field K] [CharZero K]
variable (c : Weyl.CartanWeylD5Data (Base K)) (i : K) (hi : i ^ 2 = -1)

local instance completeGenWholeRing : CommRing (FirstOriginalReciprocalRawFour K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := FirstUProduct K)
local instance completeGenDenseRing : CommRing (OldVDenseU K) :=
  inferInstanceAs (CommRing (Localization.Away (gCoeff K (MvPolynomial.X none))))
local instance completeGenCutRing (a : OriginalPublishedFrameIndex) : CommRing (OriginalRawFrameClosureRing K a.1 a.2) :=
  Ideal.Quotient.commRing (RingHom.ker (wholeRawSameSideBaseDense K a.1 a.2))

abbrev originalCompletedFiveChartRing (a : OriginalPublishedFrameIndex) :=
  secondCompletedArcTensor c (publishedRawFrameWireScalar K a) i hi

def rawOriginalCompletedFiveRead (a : OriginalPublishedFrameIndex) :
    MvPolynomial (Option (Fin 4)) (Local.BaseRing c) →+* originalCompletedFiveChartRing K c i hi a :=
  pushedGeneratorRead (originalChartReadIntoCompletion c (publishedRawFrameWireScalar K a) i hi)
    (completedTargetToSecondArcTensor c (publishedRawFrameWireScalar K a) i hi) (rawOriginalOldFiveRead K a)

theorem rawOriginalCompletedFiveRead_C (a : OriginalPublishedFrameIndex) (t : Local.BaseRing c) :
    rawOriginalCompletedFiveRead K c i hi a (MvPolynomial.C t) =
      completedTargetToSecondArcTensor c (publishedRawFrameWireScalar K a) i hi t :=
  pushedGeneratorRead_C _ _ _ t

theorem rawOriginalCompletedFiveRead_X (a : OriginalPublishedFrameIndex) (j : Option (Fin 4)) :
    rawOriginalCompletedFiveRead K c i hi a (MvPolynomial.X j) =
      originalChartReadIntoCompletion c (publishedRawFrameWireScalar K a) i hi (rawOriginalQuotientRead K a (ambientMarkedSlot K j)) := by
  unfold rawOriginalCompletedFiveRead
  rw [pushedGeneratorRead_X, rawOriginalOldFiveRead_X]

theorem rawOriginalCompletedFiveRead_surj (a : OriginalPublishedFrameIndex) :
    Function.Surjective (rawOriginalCompletedFiveRead K c i hi a) :=
  pushedGeneratorRead_surj _ _ _
    (originalChart_completed_overWire_isPushout c (publishedRawFrameWireScalar K a) i hi)
    (rawOriginalOldFiveRead_C K a) (rawOriginalOldFiveRead_surj K a)

#print axioms rawOriginalCompletedFiveRead_C
#print axioms rawOriginalCompletedFiveRead_X
#print axioms rawOriginalCompletedFiveRead_surj
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalRawFiveGenerators
