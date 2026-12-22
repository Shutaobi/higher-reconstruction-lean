import HROriginalKMPublishedCompletedRawFiveGenerators
import HROriginalKMActualPolynomialBaseChange
import HROriginalKMPushoutPrecomposeQuotient
import HROriginalKMNativeQuotientClosed
import HROriginalKMRawAmbientAffineProduct

/-! The genuine original 32 affine raw graph embeddings after the actual
two base changes are closed on their literal five-projective-coordinate
affine chart. Their square with the old independently presented raw graph
and old polynomial frame is cartesian, so no new kernel is postulated. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalRawFiveGenerators
open W4Universal UniversalResidual RawProjectiveMixedSwitch
open HROriginalRawAmbientFiveFlip HROriginalRawAmbientFiveEquiv
open HROriginalRawAmbientFiveFactor HROriginalKMMarkedAffineProduct
open HROriginalPublishedRawFrameCompletedSpec HROriginalKMRawAllExactPullbacks
open HROriginalKMOriginalArcChartCompletedRings HROriginalKMOriginalCompletedChartPushoutOverWire
open HROriginalKMFiniteGeneratorsPushout HROriginalKMPushoutPrecomposeQuotient
open HROriginalKMNativeQuotientClosed HROriginalKMNativeSpecPushout HROriginalKMPrincipalRingScheme
open GenericDoubleRoot Weyl Singular
universe u
variable (K : Type u) [Field K] [CharZero K]
variable (c i : K) (hi : i ^ 2 = -1)

local instance completedRawAffineWhole : CommRing (FirstOriginalReciprocalRawFour K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := FirstUProduct K)
local instance completedRawAffineDense : CommRing (OldVDenseU K) :=
  inferInstanceAs (CommRing (Localization.Away (gCoeff K (MvPolynomial.X none))))
local instance completedRawAffineCut (a : OriginalPublishedFrameIndex) : CommRing (OriginalRawFrameClosureRing K a.1 a.2) :=
  Ideal.Quotient.commRing (RingHom.ker (wholeRawSameSideBaseDense K a.1 a.2))

def rawPolynomialToCompletedBase : HROriginalWireBase.Raw K →+* Local.BaseRing c :=
  (wireToActualCompletedTarget c i hi).comp (rawOriginalWireQuotient K)

def rawCompletedPolynomialChartMap :
    MvPolynomial P1Slot (HROriginalWireBase.Raw K) →+* MvPolynomial P1Slot (Local.BaseRing c) :=
  MvPolynomial.map (rawPolynomialToCompletedBase K c i hi)

def rawOldChartReadOverPolynomial (a : OriginalPublishedFrameIndex) :
    MvPolynomial P1Slot (HROriginalWireBase.Raw K) →+* OriginalRawFrameClosureRing K a.1 a.2 :=
  (rawOriginalOldFiveRead K a).comp (MvPolynomial.map (rawOriginalWireQuotient K))

theorem rawOldChartReadOverPolynomial_coeff (a : OriginalPublishedFrameIndex) :
    (rawOldChartReadOverPolynomial K a).comp MvPolynomial.C =
      (publishedRawFrameWireScalar K a).comp (rawOriginalWireQuotient K) := by
  apply RingHom.ext
  intro x
  change rawOriginalOldFiveRead K a (MvPolynomial.map (rawOriginalWireQuotient K) (MvPolynomial.C x)) =
    publishedRawFrameWireScalar K a (rawOriginalWireQuotient K x)
  rw [MvPolynomial.map_C]
  exact DFunLike.congr_fun (rawOriginalOldFiveRead_C K a) (rawOriginalWireQuotient K x)

def rawOldChartReadCat (a : OriginalPublishedFrameIndex) :
    CommRingCat.of (MvPolynomial P1Slot (HROriginalWireBase.Raw K)) ⟶
      CommRingCat.of (OriginalRawFrameClosureRing K a.1 a.2) :=
  CommRingCat.ofHom (rawOldChartReadOverPolynomial K a)

def rawCompletedPolynomialChartCatMap :
    CommRingCat.of (MvPolynomial P1Slot (HROriginalWireBase.Raw K)) ⟶
      CommRingCat.of (MvPolynomial P1Slot (Local.BaseRing c)) :=
  CommRingCat.ofHom (rawCompletedPolynomialChartMap K c i hi)

def rawGraphOldToCompletedCat (a : OriginalPublishedFrameIndex) :
    CommRingCat.of (OriginalRawFrameClosureRing K a.1 a.2) ⟶
      CommRingCat.of (originalCompletedFiveChartRing K c i hi a) :=
  CommRingCat.ofHom (originalChartReadIntoCompletion c (publishedRawFrameWireScalar K a) i hi)

def rawOriginalCompletedFiveReadCat (a : OriginalPublishedFrameIndex) :
    CommRingCat.of (MvPolynomial P1Slot (Local.BaseRing c)) ⟶
      CommRingCat.of (originalCompletedFiveChartRing K c i hi a) :=
  CommRingCat.ofHom (rawOriginalCompletedFiveRead K c i hi a)

theorem rawOriginalCompletedOverPolynomialChart_isPushout (a : OriginalPublishedFrameIndex) :
    IsPushout (rawOldChartReadCat K a) (rawCompletedPolynomialChartCatMap K c i hi)
      (rawGraphOldToCompletedCat K c i hi a) (rawOriginalCompletedFiveReadCat K c i hi a) := by
  let f := publishedRawFrameWireScalar K a
  let scalar := completedTargetToSecondArcTensor c f i hi
  let old := originalChartReadIntoCompletion c f i hi
  let Q := rawOldChartReadOverPolynomial K a
  have h : pushedGeneratorRead old scalar Q = rawOriginalCompletedFiveRead K c i hi a := by
    apply MvPolynomial.ringHom_ext
    · intro x
      rw [pushedGeneratorRead_C, rawOriginalCompletedFiveRead_C]
    · intro j
      rw [pushedGeneratorRead_X, rawOriginalCompletedFiveRead_X]
      change old (rawOriginalOldFiveRead K a (MvPolynomial.map (rawOriginalWireQuotient K) (MvPolynomial.X j))) =
        old (rawOriginalQuotientRead K a (ambientMarkedSlot K j))
      rw [MvPolynomial.map_X, rawOriginalOldFiveRead_X]
  have P := pushout_precompose_surj (rawOriginalWireQuotient K) Ideal.Quotient.mk_surjective
    (originalChart_completed_overWire_isPushout c f i hi)
  have e := pushedPolynomialRead_isPushout old scalar Q P (rawOldChartReadOverPolynomial_coeff K a)
  simpa only [h, Q, old, f, rawOldChartReadCat, rawCompletedPolynomialChartCatMap, rawCompletedPolynomialChartMap,
    rawPolynomialToCompletedBase, rawGraphOldToCompletedCat, rawOriginalCompletedFiveReadCat] using e

def publishedRawCompletedChartIntoMarkedAffine (a : OriginalPublishedFrameIndex) :
    publishedRawFrameCompleted K c i hi a ⟶ markedAffine (Local.BaseRing c) P1Slot :=
  exactSpecMap (rawOriginalCompletedFiveRead K c i hi a)

theorem publishedRawCompletedChartIntoMarkedAffine_closed (a : OriginalPublishedFrameIndex) :
    Topology.IsClosedEmbedding (publishedRawCompletedChartIntoMarkedAffine K c i hi a).base :=
  nativeSpec_surjection_closed _ _ _ (rawOriginalCompletedFiveRead_surj K c i hi a)

theorem publishedRawCompletedChartIntoMarkedAffine_stalk (a : OriginalPublishedFrameIndex)
    (x : publishedRawFrameCompleted K c i hi a) :
    Function.Surjective ((publishedRawCompletedChartIntoMarkedAffine K c i hi a).stalkMap x).hom :=
  nativeSpec_surjection_stalk _ _ _ (rawOriginalCompletedFiveRead_surj K c i hi a) x

def publishedOldRawGraphIntoMarkedAffine (a : OriginalPublishedFrameIndex) :
    originalRawFrameClosureSpec K a.1 a.2 ⟶ markedAffine (HROriginalWireBase.Raw K) P1Slot :=
  exactSpecMap (rawOldChartReadOverPolynomial K a)

def publishedCompletedMarkedAffineToOld :
    markedAffine (Local.BaseRing c) P1Slot ⟶ markedAffine (HROriginalWireBase.Raw K) P1Slot :=
  exactSpecMap (rawCompletedPolynomialChartMap K c i hi)

theorem publishedRawCompletedChartIntoMarkedAffine_cartesian (a : OriginalPublishedFrameIndex) :
    IsPullback (publishedRawCompletedChartIntoMarkedAffine K c i hi a)
      (publishedRawFrameCompletedToOld K c i hi a)
      (publishedCompletedMarkedAffineToOld K c i hi) (publishedOldRawGraphIntoMarkedAffine K a) :=
  nativeSpec_of_ring_pushout (rawOriginalCompletedOverPolynomialChart_isPushout K c i hi a)

#print axioms rawOldChartReadOverPolynomial_coeff
#print axioms rawOriginalCompletedOverPolynomialChart_isPushout
#print axioms publishedRawCompletedChartIntoMarkedAffine_closed
#print axioms publishedRawCompletedChartIntoMarkedAffine_stalk
#print axioms publishedRawCompletedChartIntoMarkedAffine_cartesian

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalRawFiveGenerators
