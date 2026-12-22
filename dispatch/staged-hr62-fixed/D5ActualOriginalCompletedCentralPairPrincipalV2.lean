import D5ActualOriginalCompletedCentralCutsFaces
import HROriginalKMPrincipalPushoutLocalizationInverse

/-! Actual ordered original affine intersections stay principal on
the literal central t=0 scheme, with denominator the image of the
same completed face denominator. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalCompletedCentralCutsFaces
open CategoryTheory CategoryTheory.Limits
open HigherReconstruction.D5ActualAffine
open GenericDoubleRoot Weyl Singular
open Moment.Transfer.GeometryMap.Reduction
open HROriginalChartCentralCut HROriginalKMSixArcPairPrincipal
open HROriginalKMSixCompletedPairPrincipal HROriginalKMOriginalArcChartCompletedRings
open HROriginalKMPrincipalPushoutLocalization
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1) (a b : Option (Fin 5))

local notation "QA" => originalSixSurfaceWhole K a
local notation "QAB" => originalSixSurfacePair K a b
local notation "EA" => secondCompletedArcTensor c QA i hi
local notation "EAB" => secondCompletedArcTensor c QAB i hi
local notation "ZA" => originalCompletedCentralChartRing c QA i hi
local notation "ZAB" => originalCompletedCentralChartRing c QAB i hi

local instance originalCentralPairWholeModule : Module ZA ZA := Semiring.toModule
local instance originalCentralPairWholeAction : DistribMulAction ZA ZA :=
  (originalCentralPairWholeModule K c i hi a).toDistribMulAction

def originalCompletedCentralPairFstDen : ZA :=
  originalCompletedCentralChartProjection c QA i hi (originalSixCompletedPairFstDen K c a b i hi)

theorem originalCompletedCentralPairFst_reads_central (y : centralRing K) :
    originalCompletedCentralPairFst K c i hi a b (originalCompletedCentralChartScalar c QA i hi y) =
      originalCompletedCentralChartScalar c QAB i hi y := by
  obtain ⟨x, rfl⟩ := (timeMap c).onto y
  rw [originalCompletedCentralChartScalar_reads, originalCompletedCentralChartScalar_reads,
    originalCompletedCentralPairFst_reads, originalCompletedCentralPairFst_reads_param]

private def originalCompletedCentralPairPrincipalData :
    Data (Local.BaseRing c) (centralRing K) EA EAB ZA ZAB
      (Localization.Away (originalSixCompletedPairFstDen K c a b i hi))
      (Localization.Away (originalCompletedCentralPairFstDen K c i hi a b)) where
  d := originalSixCompletedPairFstDen K c a b i hi
  r := (timeMap c).q
  rE := completedTargetToSecondArcTensor c QA i hi
  rF := completedTargetToSecondArcTensor c QAB i hi
  b := originalSixCompletedPairFstMap K c a b i hi
  tS := originalCompletedCentralChartScalar c QA i hi
  tE := originalCompletedCentralChartProjection c QA i hi
  uS := originalCompletedCentralChartScalar c QAB i hi
  uF := originalCompletedCentralChartProjection c QAB i hi
  m := originalCompletedCentralPairFst K c i hi a b
  tPush := originalCompletedCentralChart_isPushout c QA i hi
  uPush := originalCompletedCentralChart_isPushout c QAB i hi
  bOver := RingHom.ext (originalCompletedCentralPairFst_reads_param K c i hi a b)
  mS := RingHom.ext (originalCompletedCentralPairFst_reads_central K c i hi a b)
  mE := RingHom.ext (originalCompletedCentralPairFst_reads K c i hi a b)
  e := originalSixCompletedPairFstPrincipalEquiv K c a b i hi
  read := RingHom.ext (originalSixCompletedPairFstPrincipalEquiv_reads K c a b i hi)
  oldLoc := inferInstance
  newLoc := (inferInstance : IsLocalization.Away (originalCompletedCentralPairFstDen K c i hi a b)
    (Localization.Away (originalCompletedCentralPairFstDen K c i hi a b)))

def originalCompletedCentralPairFstPrincipalEquiv :
    Localization.Away (originalCompletedCentralPairFstDen K c i hi a b) ≃+* ZAB :=
  (originalCompletedCentralPairPrincipalData K c i hi a b).principalEquiv

theorem originalCompletedCentralPairFstPrincipalEquiv_reads (x : ZA) :
    originalCompletedCentralPairFstPrincipalEquiv K c i hi a b (algebraMap _ _ x) =
      originalCompletedCentralPairFst K c i hi a b x :=
  (originalCompletedCentralPairPrincipalData K c i hi a b).principalEquiv_reads x

#print axioms originalCompletedCentralPairFst_reads_central
#print axioms originalCompletedCentralPairFstPrincipalEquiv
#print axioms originalCompletedCentralPairFstPrincipalEquiv_reads
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalCompletedCentralCutsFaces
end
