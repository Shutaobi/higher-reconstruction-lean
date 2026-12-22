import HROriginalKMNamedA34CompletedPairReadCompatibility
import HROriginalKMNamedA34CompletedRingIso
import HROriginalKMSixCompletedPairSwap

/-! The two localization arrows and both orientation changes on the
named adjacent charts are the actual maps of the already glued
completed atlas. This is native arrow naturality of the completed
wire pushouts, not a choice of abstract isomorphisms of charts. -/

open CategoryTheory
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMNamedA34CompletedRingArrows

open OriginalRatioAmbient OriginalRatioAmbient.HROriginalKMNamedA34AtlasPairPushouts
open HROriginalKMSixChartSurfaceRingDiagram HROriginalKMSixPairSwapRing HROriginalKMSixArcPairPrincipal
open HROriginalKMSixCompletedPairPrincipal HROriginalKMSixCompletedPairSwap
open HROriginalKMNamedA34CompletedChartPresentations HROriginalKMNamedA34CompletedPairPresentations
open HROriginalKMNamedA34CompletedRingIso HROriginalKMNamedA34CompletedPairReadCompatibility
open HROriginalKMOriginalCompletedChartCanonicalIso
universe u
variable {K : Type u} [Field K] [CharZero K]
variable (c : K) (i : {z : K // z ^ 2 = -1}) (hV : A34OldVCompletedPushout c i)

local instance namedA34CompletedThirdAction : DistribMulAction (ThirdPivot c i) (ThirdPivot c i) :=
  (@Semiring.toModule (ThirdPivot c i) (Ideal.Quotient.semiring (thirdPivotIdeal c i))).toDistribMulAction
local instance namedA34CompletedFourthAction : DistribMulAction (FourthPivot c i) (FourthPivot c i) :=
  (@Semiring.toModule (FourthPivot c i) (Ideal.Quotient.semiring (fourthPivotIdeal c i))).toDistribMulAction

local notation "a₃" => (some (2 : Fin 5))
local notation "a₄" => (some (3 : Fin 5))

theorem namedA34ThirdCompletedRingIso_leg :
    (namedA34ThirdCompletedRingIso c i hV).hom ≫ CommRingCat.ofHom (two34Open c i) =
      CommRingCat.ofHom (originalSixCompletedPairFstMap K c a₃ a₄ i.1 i.2) ≫
        (namedA34ThirdPairCompletedRingIso c i hV).hom :=
  originalCompletedChartCanonicalIso_natural c (originalSixSurfaceWhole K a₃) i.1 i.2
    (namedA34ChartThirdRead c i) (namedA34ThirdCompletedScalar c i) (namedA34ThirdChart_completed_pushout c i hV)
    (originalSixSurfacePair K a₃ a₄) (originalSixPairFstRing K a₃ a₄).hom rfl
    (namedA34ThirdAtlasPairRead c i) (namedA34ThirdPairCompletedScalar c i) (namedA34ThirdPair_completed_pushout c i hV)
    (two34Open c i) (namedA34CompletedThirdLeg_old c i) (namedA34CompletedThirdLeg_base c i)

theorem namedA34FourthCompletedRingIso_leg :
    (namedA34FourthCompletedRingIso c i hV).hom ≫ CommRingCat.ofHom (three34Open c i) =
      CommRingCat.ofHom (originalSixCompletedPairFstMap K c a₄ a₃ i.1 i.2) ≫
        (namedA34FourthPairCompletedRingIso c i hV).hom :=
  originalCompletedChartCanonicalIso_natural c (originalSixSurfaceWhole K a₄) i.1 i.2
    (namedA34ChartFourthRead c i) (namedA34FourthCompletedScalar c i) (namedA34FourthChart_completed_pushout c i hV)
    (originalSixSurfacePair K a₄ a₃) (originalSixPairFstRing K a₄ a₃).hom rfl
    (namedA34FourthAtlasPairRead c i) (namedA34FourthPairCompletedScalar c i) (namedA34FourthPair_completed_pushout c i hV)
    (three34Open c i) (namedA34CompletedFourthLeg_old c i) (namedA34CompletedFourthLeg_base c i)

theorem namedA34CompletedRingIso_swap34 :
    (namedA34FourthPairCompletedRingIso c i hV).hom ≫ CommRingCat.ofHom (actual_adjacent34_overlap c i).symm.toRingHom =
      CommRingCat.ofHom (originalSixCompletedPairSwapMap K c a₃ a₄ i.1 i.2) ≫
        (namedA34ThirdPairCompletedRingIso c i hV).hom :=
  originalCompletedChartCanonicalIso_natural c (originalSixSurfacePair K a₄ a₃) i.1 i.2
    (namedA34FourthAtlasPairRead c i) (namedA34FourthPairCompletedScalar c i) (namedA34FourthPair_completed_pushout c i hV)
    (originalSixSurfacePair K a₃ a₄) (originalSixPairSwapRing K a₃ a₄).hom
    (originalSixPairSwapRing_over K a₃ a₄)
    (namedA34ThirdAtlasPairRead c i) (namedA34ThirdPairCompletedScalar c i) (namedA34ThirdPair_completed_pushout c i hV)
    (actual_adjacent34_overlap c i).symm.toRingHom (namedA34CompletedSwap34_old c i) (namedA34CompletedSwap34_base c i)

theorem namedA34CompletedRingIso_swap43 :
    (namedA34ThirdPairCompletedRingIso c i hV).hom ≫ CommRingCat.ofHom (actual_adjacent34_overlap c i).toRingHom =
      CommRingCat.ofHom (originalSixCompletedPairSwapMap K c a₄ a₃ i.1 i.2) ≫
        (namedA34FourthPairCompletedRingIso c i hV).hom :=
  originalCompletedChartCanonicalIso_natural c (originalSixSurfacePair K a₃ a₄) i.1 i.2
    (namedA34ThirdAtlasPairRead c i) (namedA34ThirdPairCompletedScalar c i) (namedA34ThirdPair_completed_pushout c i hV)
    (originalSixSurfacePair K a₄ a₃) (originalSixPairSwapRing K a₄ a₃).hom
    (originalSixPairSwapRing_over K a₄ a₃)
    (namedA34FourthAtlasPairRead c i) (namedA34FourthPairCompletedScalar c i) (namedA34FourthPair_completed_pushout c i hV)
    (actual_adjacent34_overlap c i).toRingHom (namedA34CompletedSwap43_old c i) (namedA34CompletedSwap43_base c i)

#print axioms namedA34ThirdCompletedRingIso_leg
#print axioms namedA34FourthCompletedRingIso_leg
#print axioms namedA34CompletedRingIso_swap34
#print axioms namedA34CompletedRingIso_swap43

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMNamedA34CompletedRingArrows
