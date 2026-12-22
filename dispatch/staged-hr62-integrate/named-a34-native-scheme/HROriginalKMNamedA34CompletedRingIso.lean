import HROriginalKMNamedA34CompletedPairPresentations
import HROriginalKMOriginalCompletedChartCanonicalIso

/-! Canonical ring isomorphisms of the four *actual* completed
presentations: both whole chart rings and both oriented overlap rings.
The original three-layer base change is not abbreviated to arbitrary
compatible maps: the proof constructs these by uniqueness of pushouts. -/

open CategoryTheory
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMNamedA34CompletedRingIso

open UniversalResidual OriginalRatioAmbient OriginalRatioAmbient.HROriginalKMNamedA34AtlasPairPushouts
open HROriginalKMSixArcPairPrincipal HROriginalKMNamedA34CompletedChartPresentations HROriginalKMNamedA34CompletedPairPresentations
open HROriginalKMOriginalArcChartCompletedRings HROriginalKMOriginalCompletedChartCanonicalIso
universe u
variable {K : Type u} [Field K] [CharZero K]
variable (c : K) (i : {z : K // z ^ 2 = -1})
variable (hV : A34OldVCompletedPushout c i)

local instance namedA34CompletedThirdRing : CommRing (ThirdPivot c i) :=
  Ideal.Quotient.commRing (thirdPivotIdeal c i)
local instance namedA34CompletedFourthRing : CommRing (FourthPivot c i) :=
  Ideal.Quotient.commRing (fourthPivotIdeal c i)

def namedA34ThirdCompletedRingIso :
    CommRingCat.of (secondCompletedArcTensor c (originalSixSurfaceWhole K (some (2 : Fin 5))) i.1 i.2) ≅
      CommRingCat.of (ThirdPivot c i) :=
  originalCompletedChartCanonicalIso c (originalSixSurfaceWhole K (some (2 : Fin 5))) i.1 i.2
    (namedA34ChartThirdRead c i) (namedA34ThirdCompletedScalar c i) (namedA34ThirdChart_completed_pushout c i hV)

def namedA34FourthCompletedRingIso :
    CommRingCat.of (secondCompletedArcTensor c (originalSixSurfaceWhole K (some (3 : Fin 5))) i.1 i.2) ≅
      CommRingCat.of (FourthPivot c i) :=
  originalCompletedChartCanonicalIso c (originalSixSurfaceWhole K (some (3 : Fin 5))) i.1 i.2
    (namedA34ChartFourthRead c i) (namedA34FourthCompletedScalar c i) (namedA34FourthChart_completed_pushout c i hV)

def namedA34ThirdPairCompletedRingIso :
    CommRingCat.of (secondCompletedArcTensor c (originalSixSurfacePair K (some (2 : Fin 5)) (some (3 : Fin 5))) i.1 i.2) ≅
      CommRingCat.of (ThirdNextOpen c i) :=
  originalCompletedChartCanonicalIso c (originalSixSurfacePair K (some (2 : Fin 5)) (some (3 : Fin 5))) i.1 i.2
    (namedA34ThirdAtlasPairRead c i) (namedA34ThirdPairCompletedScalar c i) (namedA34ThirdPair_completed_pushout c i hV)

def namedA34FourthPairCompletedRingIso :
    CommRingCat.of (secondCompletedArcTensor c (originalSixSurfacePair K (some (3 : Fin 5)) (some (2 : Fin 5))) i.1 i.2) ≅
      CommRingCat.of (FourthPreviousOpen c i) :=
  originalCompletedChartCanonicalIso c (originalSixSurfacePair K (some (3 : Fin 5)) (some (2 : Fin 5))) i.1 i.2
    (namedA34FourthAtlasPairRead c i) (namedA34FourthPairCompletedScalar c i) (namedA34FourthPair_completed_pushout c i hV)

#print axioms namedA34ThirdCompletedRingIso
#print axioms namedA34FourthCompletedRingIso
#print axioms namedA34ThirdPairCompletedRingIso
#print axioms namedA34FourthPairCompletedRingIso

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMNamedA34CompletedRingIso
