import HROriginalKMPublishedIndependentCompleted
import HROriginalKMOriginalCompletedChartPushoutOverWire
import HROriginalKMNativeSpecPushout

/-! All thirty-two original marked affine graph charts after the
same two genuine ring base changes. Localize or quotient nothing
new after specializing, and retain the literal old scalar map. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedRawFrameCompletedSpec
open W4Universal UniversalResidual HROriginalKMIndependentOldRawAtlas HROriginalKMRawAllExactPullbacks
open HROriginalKMOriginalArcChartCompletedRings HROriginalKMOriginalCompletedChartPushoutOverWire
open HROriginalKMOriginalWireArcEquation HROriginalKMSixCompletedContraction HROriginalKMSixCompletedToArc
open HROriginalKMPrincipalRingScheme HROriginalKMNativeSpecPushout
universe u
variable (K : Type u) [Field K] [CharZero K]

local instance publishedBeforeWire_ambient : CommRing (FirstOriginalReciprocalRawFour K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := FirstUProduct K)
local instance publishedOldDenseRing : CommRing (OldVDenseU K) :=
  inferInstanceAs (CommRing (Localization.Away (gCoeff K (MvPolynomial.X none))))
local instance publishedOriginalRawCut (s : Bool) (f : Fin 4 → Bool) : CommRing (OriginalRawFrameClosureRing K s f) :=
  Ideal.Quotient.commRing (RingHom.ker (wholeRawSameSideBaseDense K s f))

def publishedRawFrameWireScalar (a : OriginalPublishedFrameIndex) :
    HROriginalWireBase.Surface K →+* OriginalRawFrameClosureRing K a.1 a.2 :=
  originalWholeRawGraphSurfaceRead K a.1 a.2

variable (c i : K) (hi : i ^ 2 = -1)

abbrev publishedRawFrameCompleted (a : OriginalPublishedFrameIndex) : Scheme.{u} :=
  Spec (CommRingCat.of (secondCompletedArcTensor c (publishedRawFrameWireScalar K a) i hi))

def publishedRawFrameCompletedToOld (a : OriginalPublishedFrameIndex) :
    publishedRawFrameCompleted K c i hi a ⟶ originalRawFrameClosureSpec K a.1 a.2 :=
  exactSpecMap (originalChartReadIntoCompletion c (publishedRawFrameWireScalar K a) i hi)

def publishedRawFrameCompletedToTarget (a : OriginalPublishedFrameIndex) :
    publishedRawFrameCompleted K c i hi a ⟶ Spec (CommRingCat.of (Local.BaseRing c)) :=
  exactSpecMap (completedTargetToSecondArcTensor c (publishedRawFrameWireScalar K a) i hi)

theorem publishedCompletedAdicWire_reads :
    originalSixCompletedAdicMap K c ≫ exactSpecMap (wireToAffineArc c i hi) =
      exactSpecMap (wireToActualCompletedTarget c i hi) := by
  change exactSpecMap (morphism c) ≫ exactSpecMap (wireToAffineArc c i hi) = _
  simp only [wireToActualCompletedTarget, exactSpecMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp]

theorem publishedRawFrameCompleted_isPullback (a : OriginalPublishedFrameIndex) :
    IsPullback (publishedRawFrameCompletedToOld K c i hi a) (publishedRawFrameCompletedToTarget K c i hi a)
      (independentOldRawChartIncl K a ≫ independentOldRawWireProjection K)
      (originalSixCompletedAdicMap K c ≫ exactSpecMap (wireToAffineArc c i hi)) := by
  rw [independentOldRawWireProjection_reads, publishedCompletedAdicWire_reads]
  exact (nativeSpec_of_ring_pushout (originalChart_completed_overWire_isPushout c (publishedRawFrameWireScalar K a) i hi)).flip

#print axioms publishedCompletedAdicWire_reads
#print axioms publishedRawFrameCompleted_isPullback
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedRawFrameCompletedSpec
