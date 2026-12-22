import D5ActualOriginalCompletedChartCentralCut
import D5ActualCentralCutFaceMap
import HROriginalKMSixCompletedPairSwap

/-! Both distinguished face maps of every actual completed ordered
overlap descend to the same literal t=0 ring. The compared parameter
is carried by the same completed contraction, not any t with the
same vanishing support. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalCompletedCentralCutsFaces
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HigherReconstruction.D5ActualAffine
open GenericDoubleRoot Weyl Singular
open HROriginalChartCentralCut HROriginalKMNativeSpecPushout
open HROriginalKMSixChartSurfaceRingDiagram HROriginalKMSixArcPairPrincipal
open HROriginalKMSixCompletedPairPrincipal HROriginalKMSixCompletedPairSwap
open HROriginalKMOriginalArcChartFunctor HROriginalKMOriginalArcChartCompletedRings
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1) (a b : Option (Fin 5))

local notation "QA" => originalSixSurfaceWhole K a
local notation "QB" => originalSixSurfaceWhole K b
local notation "QAB" => originalSixSurfacePair K a b
local notation "AT" => completedTargetToSecondArcTensor c QA i hi
local notation "BT" => completedTargetToSecondArcTensor c QB i hi
local notation "ABT" => completedTargetToSecondArcTensor c QAB i hi

theorem originalCompletedCentralPairFst_reads_param (x : Local.BaseRing c) :
    originalSixCompletedPairFstMap K c a b i hi (AT x) = ABT x :=
  originalChart_secondArcMap_reads_completed_target c QA QAB (originalSixPairFstRing K a b).hom rfl i hi x

theorem originalCompletedCentralPairSnd_reads_param (x : Local.BaseRing c) :
    originalSixCompletedPairSndMap K c a b i hi (BT x) = ABT x :=
  originalChart_secondArcMap_reads_completed_target c QB QAB (originalSixPairSndRing K a b).hom
    (originalSixSurfacePair_snd K a b) i hi x

def originalCompletedCentralPairFst :
    originalCompletedCentralChartRing c QA i hi →+* originalCompletedCentralChartRing c QAB i hi :=
  actualCentralCutFaceMap (originalSixCompletedPairFstMap K c a b i hi) (AT (Local.time c)) (ABT (Local.time c))
    (originalCompletedCentralPairFst_reads_param K c i hi a b (Local.time c))

def originalCompletedCentralPairSnd :
    originalCompletedCentralChartRing c QB i hi →+* originalCompletedCentralChartRing c QAB i hi :=
  actualCentralCutFaceMap (originalSixCompletedPairSndMap K c a b i hi) (BT (Local.time c)) (ABT (Local.time c))
    (originalCompletedCentralPairSnd_reads_param K c i hi a b (Local.time c))

theorem originalCompletedCentralPairFst_reads (x : secondCompletedArcTensor c QA i hi) :
    originalCompletedCentralPairFst K c i hi a b (originalCompletedCentralChartProjection c QA i hi x) =
      originalCompletedCentralChartProjection c QAB i hi (originalSixCompletedPairFstMap K c a b i hi x) :=
  actualCentralCutFaceMap_reads _ _ _
    (originalCompletedCentralPairFst_reads_param K c i hi a b (Local.time c)) x

theorem originalCompletedCentralPairSnd_reads (x : secondCompletedArcTensor c QB i hi) :
    originalCompletedCentralPairSnd K c i hi a b (originalCompletedCentralChartProjection c QB i hi x) =
      originalCompletedCentralChartProjection c QAB i hi (originalSixCompletedPairSndMap K c a b i hi x) :=
  actualCentralCutFaceMap_reads _ _ _
    (originalCompletedCentralPairSnd_reads_param K c i hi a b (Local.time c)) x

theorem originalCompletedCentralPairFst_isPullback :
    IsPullback (Spec.map (CommRingCat.ofHom (originalCompletedCentralChartProjection c QAB i hi)))
      (Spec.map (CommRingCat.ofHom (originalCompletedCentralPairFst K c i hi a b)))
      (Spec.map (CommRingCat.ofHom (originalSixCompletedPairFstMap K c a b i hi)))
      (Spec.map (CommRingCat.ofHom (originalCompletedCentralChartProjection c QA i hi))) :=
  nativeSpec_of_ring_pushout (actualCentralCutFace_ring_pushout _ _ _
    (originalCompletedCentralPairFst_reads_param K c i hi a b (Local.time c)))

theorem originalCompletedCentralPairSnd_isPullback :
    IsPullback (Spec.map (CommRingCat.ofHom (originalCompletedCentralChartProjection c QAB i hi)))
      (Spec.map (CommRingCat.ofHom (originalCompletedCentralPairSnd K c i hi a b)))
      (Spec.map (CommRingCat.ofHom (originalSixCompletedPairSndMap K c a b i hi)))
      (Spec.map (CommRingCat.ofHom (originalCompletedCentralChartProjection c QB i hi))) :=
  nativeSpec_of_ring_pushout (actualCentralCutFace_ring_pushout _ _ _
    (originalCompletedCentralPairSnd_reads_param K c i hi a b (Local.time c)))

#print axioms originalCompletedCentralPairFst_reads_param
#print axioms originalCompletedCentralPairSnd_reads_param
#print axioms originalCompletedCentralPairFst_reads
#print axioms originalCompletedCentralPairSnd_reads
#print axioms originalCompletedCentralPairFst_isPullback
#print axioms originalCompletedCentralPairSnd_isPullback
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalCompletedCentralCutsFaces
end
