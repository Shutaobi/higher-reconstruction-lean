import HROriginalKMPublishedCompletedRawFiveGenerators

/-! Recover the complete base and the five original marked ambient
ratios of an actual completed raw graph field point.  This is the
literal polynomial read on the same independently presented chart. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalRawFiveGenerators
open HigherReconstruction.D5Contact.Formal.Geometry
open W4Universal UniversalResidual RawProjectiveMixedSwitch
open HROriginalPublishedRawFrameCompletedSpec HROriginalKMRawAllExactPullbacks
open HROriginalKMOriginalArcChartCompletedRings HROriginalKMOriginalCompletedChartPushoutOverWire
open HROriginalRawAmbientFiveFlip
universe u v
variable (K : Type u) [Field K] [CharZero K]
variable (c i : K) (hi : i ^ 2 = -1)

local instance completedFiveFieldReadWholeRing : CommRing (FirstOriginalReciprocalRawFour K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := FirstUProduct K)
local instance completedFiveFieldReadDenseRing : CommRing (OldVDenseU K) :=
  inferInstanceAs (CommRing (Localization.Away (gCoeff K (MvPolynomial.X none))))
local instance completedFiveFieldReadCutRing (a : OriginalPublishedFrameIndex) :
    CommRing (OriginalRawFrameClosureRing K a.1 a.2) :=
  Ideal.Quotient.commRing (RingHom.ker (wholeRawSameSideBaseDense K a.1 a.2))

variable {F : Type v} [CommRing F]
variable (a : OriginalPublishedFrameIndex) (g : originalCompletedFiveChartRing K c i hi a →+* F)

def actualCompletedRawFiveFieldBase : Local.BaseRing c →+* F :=
  g.comp (completedTargetToSecondArcTensor c (publishedRawFrameWireScalar K a) i hi)

def actualCompletedRawFiveFieldSlot (j : Option (Fin 4)) : F :=
  g (originalChartReadIntoCompletion c (publishedRawFrameWireScalar K a) i hi
    (rawOriginalQuotientRead K a (ambientMarkedSlot K j)))

theorem actualCompletedRawFiveField_read :
    g.comp (rawOriginalCompletedFiveRead K c i hi a) =
      MvPolynomial.eval₂Hom (actualCompletedRawFiveFieldBase K c i hi a g)
        (actualCompletedRawFiveFieldSlot K c i hi a g) := by
  apply MvPolynomial.ringHom_ext
  · intro t
    change g (rawOriginalCompletedFiveRead K c i hi a (MvPolynomial.C t)) =
      MvPolynomial.eval₂Hom (actualCompletedRawFiveFieldBase K c i hi a g)
        (actualCompletedRawFiveFieldSlot K c i hi a g) (MvPolynomial.C t)
    simp only [rawOriginalCompletedFiveRead_C, MvPolynomial.eval₂Hom_C,
      actualCompletedRawFiveFieldBase, RingHom.comp_apply]
  · intro j
    change g (rawOriginalCompletedFiveRead K c i hi a (MvPolynomial.X j)) =
      MvPolynomial.eval₂Hom (actualCompletedRawFiveFieldBase K c i hi a g)
        (actualCompletedRawFiveFieldSlot K c i hi a g) (MvPolynomial.X j)
    simp only [rawOriginalCompletedFiveRead_X, MvPolynomial.eval₂Hom_X', actualCompletedRawFiveFieldSlot]

#print axioms actualCompletedRawFiveField_read
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalRawFiveGenerators
