import D5ActualModulePullbackNativeCanonical
import D5ActualIndependentOldChosenBundlePullbackUnits

/-! Native pullbacks of the same old chosen module along the two
original arrows. The second object uses the very first pullback,
and neither module nor adjunction unit is a supplied variable. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMArcManuscriptCoordinates
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5ActualAffine
open KMOverlap.UniversalSixth
open HROriginalKMIndependentOldRawAtlas HROriginalKMSixArcGlued HROriginalKMSixArcToOld
open HROriginalKMSixCompletedGlued HROriginalKMSixCompletedToArc
universe u

variable (K : Type u) [Field K] [CharZero K] (c : K)
variable (U : (independentOldRawScheme K).Modules)

def nativeD5OriginalSameUArcPullback : (originalSixArcGlued K c).Modules :=
  (nativeActualMathlibModulePullback (originalSixArcToOld K c)).obj
    (nativeD5IndependentOldTransportedBundle K U)

def nativeD5OriginalSameUArcPullbackUnit :
    NativeActualRelativeSectionUnit (originalSixArcToOld K c)
      (nativeD5IndependentOldTransportedBundle K U) (nativeD5OriginalSameUArcPullback K c U) :=
  nativeActualMathlibModulePullbackUnit _ _

theorem nativeD5OriginalSameUArcPullbackUnit_isCanonical :
    (nativeD5OriginalSameUArcPullbackUnit K c U).IsCanonicalPullbackUnit :=
  nativeActualMathlibModulePullbackUnit_isCanonical _ _

variable (i : K) (hi : i ^ 2 = -1)

def nativeD5OriginalSameUCompletedPullback : (originalSixCompletedGlued K c i hi).Modules :=
  (nativeActualMathlibModulePullback (originalSixCompletedToArc K c i hi)).obj
    (nativeD5OriginalSameUArcPullback K c U)

def nativeD5OriginalSameUCompletedPullbackUnit :
    NativeActualRelativeSectionUnit (originalSixCompletedToArc K c i hi)
      (nativeD5OriginalSameUArcPullback K c U) (nativeD5OriginalSameUCompletedPullback K c U i hi) :=
  nativeActualMathlibModulePullbackUnit _ _

theorem nativeD5OriginalSameUCompletedPullbackUnit_isCanonical :
    (nativeD5OriginalSameUCompletedPullbackUnit K c U i hi).IsCanonicalPullbackUnit :=
  nativeActualMathlibModulePullbackUnit_isCanonical _ _

#print axioms nativeD5OriginalSameUArcPullback
#print axioms nativeD5OriginalSameUArcPullbackUnit
#print axioms nativeD5OriginalSameUArcPullbackUnit_isCanonical
#print axioms nativeD5OriginalSameUCompletedPullback
#print axioms nativeD5OriginalSameUCompletedPullbackUnit
#print axioms nativeD5OriginalSameUCompletedPullbackUnit_isCanonical
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMArcManuscriptCoordinates
end
