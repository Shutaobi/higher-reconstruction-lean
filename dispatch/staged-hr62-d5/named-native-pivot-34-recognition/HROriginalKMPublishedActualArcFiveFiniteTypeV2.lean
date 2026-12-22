import HROriginalKMPublishedOldRawFiveGenerators
import HROriginalKMFiniteGeneratorsPushout
import HROriginalKMOriginalCompletedChartPushoutOverWire
import Mathlib.RingTheory.FiniteType

/-! The actual first (before completion) arc chart rings are finite
type over the same genuine affine contraction target.  This is the
finite-type input to base change of regular ring maps. It is not inferred
by descending finite type from the completed chart. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalRawFiveGenerators
open HigherReconstruction.D5Contact.Formal.Geometry
open W4Universal UniversalResidual RawProjectiveMixedSwitch
open HROriginalPublishedRawFrameCompletedSpec HROriginalKMRawAllExactPullbacks
open HROriginalKMOriginalArcChartCompletedRings HROriginalKMOriginalCompletedChartPushoutOverWire
open HROriginalKMFiniteGeneratorsPushout HROriginalRawAmbientFiveFlip
universe u
variable (K : Type u) [Field K] [CharZero K]
variable (c i : K) (hi : i ^ 2 = -1)

local instance arcFiveGenWholeRing : CommRing (FirstOriginalReciprocalRawFour K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := FirstUProduct K)
local instance arcFiveGenDenseRing : CommRing (OldVDenseU K) :=
  inferInstanceAs (CommRing (Localization.Away (gCoeff K (MvPolynomial.X none))))
local instance arcFiveGenCutRing (a : OriginalPublishedFrameIndex) :
    CommRing (OriginalRawFrameClosureRing K a.1 a.2) :=
  Ideal.Quotient.commRing (RingHom.ker (wholeRawSameSideBaseDense K a.1 a.2))

abbrev originalArcFiveChartRing (a : OriginalPublishedFrameIndex) :=
  firstArcTensor c (publishedRawFrameWireScalar K a)

def rawOriginalArcFiveRead (a : OriginalPublishedFrameIndex) :
    MvPolynomial (Option (Fin 4)) (HigherReconstruction.D5Contact.Formal.Geometry.Affine.Surface c) →+* originalArcFiveChartRing K c a :=
  pushedGeneratorRead (chartToFirstArcTensor c (publishedRawFrameWireScalar K a))
    (affineTargetToFirstArc c (publishedRawFrameWireScalar K a) i hi) (rawOriginalOldFiveRead K a)

theorem rawOriginalArcFiveRead_C (a : OriginalPublishedFrameIndex) (t : HigherReconstruction.D5Contact.Formal.Geometry.Affine.Surface c) :
    rawOriginalArcFiveRead K c i hi a (MvPolynomial.C t) =
      affineTargetToFirstArc c (publishedRawFrameWireScalar K a) i hi t :=
  pushedGeneratorRead_C _ _ _ t

theorem rawOriginalArcFiveRead_surj (a : OriginalPublishedFrameIndex) :
    Function.Surjective (rawOriginalArcFiveRead K c i hi a) :=
  pushedGeneratorRead_surj _ _ _
    (originalChart_arc_overWire_isPushout c (publishedRawFrameWireScalar K a) i hi)
    (rawOriginalOldFiveRead_C K a) (rawOriginalOldFiveRead_surj K a)

def originalArcChartAlgebra (a : OriginalPublishedFrameIndex) :
    Algebra (HigherReconstruction.D5Contact.Formal.Geometry.Affine.Surface c) (originalArcFiveChartRing K c a) :=
  (affineTargetToFirstArc c (publishedRawFrameWireScalar K a) i hi).toAlgebra

def originalArcChartGeneratorAlgHom (a : OriginalPublishedFrameIndex) :
    letI := originalArcChartAlgebra K c i hi a
    MvPolynomial (Option (Fin 4)) (HigherReconstruction.D5Contact.Formal.Geometry.Affine.Surface c) →ₐ[HigherReconstruction.D5Contact.Formal.Geometry.Affine.Surface c]
      originalArcFiveChartRing K c a := by
  letI := originalArcChartAlgebra K c i hi a
  exact { toRingHom := rawOriginalArcFiveRead K c i hi a
          commutes' := rawOriginalArcFiveRead_C K c i hi a }

theorem actualOriginalRawArcChart_finiteType (a : OriginalPublishedFrameIndex) :
    letI := originalArcChartAlgebra K c i hi a
    Algebra.FiniteType (HigherReconstruction.D5Contact.Formal.Geometry.Affine.Surface c) (originalArcFiveChartRing K c a) := by
  letI := originalArcChartAlgebra K c i hi a
  exact Algebra.FiniteType.of_surjective (originalArcChartGeneratorAlgHom K c i hi a)
    (rawOriginalArcFiveRead_surj K c i hi a)

#print axioms rawOriginalArcFiveRead_C
#print axioms rawOriginalArcFiveRead_surj
#print axioms actualOriginalRawArcChart_finiteType
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalRawFiveGenerators
