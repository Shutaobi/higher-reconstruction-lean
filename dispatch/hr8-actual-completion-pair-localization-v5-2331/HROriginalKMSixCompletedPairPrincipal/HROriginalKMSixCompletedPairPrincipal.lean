import HROriginalKMSixArcPairPrincipal
import HROriginalKMPrincipalPushoutLocalizationInverse

/-! The actual completion takes the 36 old principal chart intersections
to the same principal opens. Use the two already checked *actual*
categorical adic pushouts, without reducing a completed ring to some
newly elaborated tensor instance. -/

noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMSixCompletedPairPrincipal

open CategoryTheory
open GenericDoubleRoot Weyl Singular
open HROriginalKMSixChartSurfaceRingDiagram HROriginalKMSixArcPairPrincipal
open HROriginalKMOriginalArcChartCompletedRings HROriginalKMOriginalArcChartFunctor HROriginalKMOriginalArcTensorPushouts
open HROriginalKMPrincipalPushoutLocalization
universe u
variable (K : Type u) [Field K] [CharZero K]
variable (c : K) (a b : Option (Fin 5)) (i : K) (hi : i ^ 2 = -1)

local notation "QA" => originalSixSurfaceWhole K a
local notation "QB" => originalSixSurfacePair K a b
local notation "EA" => firstArcTensor c QA
local notation "EB" => firstArcTensor c QB
local notation "TA" => secondCompletedArcTensor c QA i hi
local notation "TB" => secondCompletedArcTensor c QB i hi

def originalSixCompletedPairFstMap : TA →+* TB :=
  originalChart_secondArcMap c QA QB (originalSixPairFstRing K a b).hom rfl i hi

def originalSixCompletedPairFstDen : TA :=
  firstArcToSecondArcTensor c QA i hi (originalSixArcPairFstDen K c a b)

private def completedPrincipalData :
    Data (Surface c) (Local.BaseRing c) EA EB TA TB (Localization.Away (originalSixArcPairFstDen K c a b))
      (Localization.Away (originalSixCompletedPairFstDen K c a b i hi)) where
  d := originalSixArcPairFstDen K c a b
  r := morphism c
  rE := affineTargetToFirstArc c QA i hi
  rF := affineTargetToFirstArc c QB i hi
  b := originalSixArcPairFstMap K c a b
  tS := completedTargetToSecondArcTensor c QA i hi
  tE := firstArcToSecondArcTensor c QA i hi
  uS := completedTargetToSecondArcTensor c QB i hi
  uF := firstArcToSecondArcTensor c QB i hi
  m := originalSixCompletedPairFstMap K c a b i hi
  tPush := originalChart_completion_ring_pushout c QA i hi
  uPush := originalChart_completion_ring_pushout c QB i hi
  bOver := originalChart_firstArcMap_over_actual_target c QA QB (originalSixPairFstRing K a b).hom rfl i hi
  mS := RingHom.ext (originalChart_secondArcMap_reads_completed_target c QA QB (originalSixPairFstRing K a b).hom rfl i hi)
  mE := RingHom.ext (originalChart_secondArcMap_reads_first_chart c QA QB (originalSixPairFstRing K a b).hom rfl i hi)
  e := originalSixArcPairFstPrincipalEquiv K c a b
  read := RingHom.ext (originalSixArcPairFstPrincipalEquiv_reads K c a b)
  oldLoc := inferInstance
  newLoc := (inferInstance : IsLocalization.Away (originalSixCompletedPairFstDen K c a b i hi)
    (Localization.Away (originalSixCompletedPairFstDen K c a b i hi)))

def originalSixCompletedPairFstPrincipalEquiv :
    Localization.Away (originalSixCompletedPairFstDen K c a b i hi) ≃+* TB :=
  (completedPrincipalData K c a b i hi).principalEquiv

theorem originalSixCompletedPairFstPrincipalEquiv_reads (z : TA) :
    originalSixCompletedPairFstPrincipalEquiv K c a b i hi
        (algebraMap TA (Localization.Away (originalSixCompletedPairFstDen K c a b i hi)) z) =
      originalSixCompletedPairFstMap K c a b i hi z :=
  (completedPrincipalData K c a b i hi).principalEquiv_reads z

#print axioms originalSixCompletedPairFstPrincipalEquiv
#print axioms originalSixCompletedPairFstPrincipalEquiv_reads

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMSixCompletedPairPrincipal
