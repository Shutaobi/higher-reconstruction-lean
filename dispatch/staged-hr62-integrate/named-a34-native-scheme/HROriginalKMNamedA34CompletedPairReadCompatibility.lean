import HROriginalKMNamedA34CompletedPairPresentations
import D5GeoKMNamedNativePivot34ExactTransitionSquare
import HROriginalKMSecondVAtlasPairs

/-! The independent marked native chart maps, overlap maps, and old
ordered atlas arrows agree on their actual reads. The equalities on
the completed scalar come from the same old native V coefficient,
not from an isomorphism of bare rings. -/

noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMNamedA34CompletedPairReadCompatibility

open GenericDoubleRoot W4Universal UniversalResidual
open OriginalRatioAmbient OriginalRatioAmbient.HROriginalKMNamedA34AtlasReindex
open OriginalRatioAmbient.HROriginalKMNamedA34AtlasPairPushouts
open OriginalRatioAmbient.HROriginalSecondPivotBands OriginalRatioAmbient.HROriginalSecondVAtlasPairs
open HROriginalKMNamedA34CompletedChartPresentations HROriginalKMNamedA34CompletedPairPresentations
universe u
variable {K : Type u} [Field K] [CharZero K]
variable (c : K) (i : {z : K // z ^ 2 = -1})

local instance namedA34ReadThirdRing : CommRing (ThirdPivot c i) :=
  Ideal.Quotient.commRing (thirdPivotIdeal c i)
local instance namedA34ReadFourthRing : CommRing (FourthPivot c i) :=
  Ideal.Quotient.commRing (fourthPivotIdeal c i)
local instance namedA34ReadThirdAction : DistribMulAction (ThirdPivot c i) (ThirdPivot c i) :=
  (@Semiring.toModule (ThirdPivot c i) (Ideal.Quotient.semiring (thirdPivotIdeal c i))).toDistribMulAction
local instance namedA34ReadFourthAction : DistribMulAction (FourthPivot c i) (FourthPivot c i) :=
  (@Semiring.toModule (FourthPivot c i) (Ideal.Quotient.semiring (fourthPivotIdeal c i))).toDistribMulAction

theorem namedA34CompletedThirdLeg_old :
    (two34Open c i).comp (namedA34ChartThirdRead c i) =
      (namedA34ThirdAtlasPairRead c i).comp (openSwitchedPivot K 2 (slotBand 2 3)) := by
  apply RingHom.ext
  intro x
  change two34Open c i (nativeThirdNamedEquiv c i (residualNative c i 2 x)) =
    namedA34SpecializeThird c i (namedA34ThirdAtlasRead K (openSwitchedPivot K 2 (slotBand 2 3) x))
  exact (namedA34SpecializeThird_read c i x).symm.trans
    (congrArg (namedA34SpecializeThird c i) (DFunLike.congr_fun (namedA34ThirdAtlasRead_open K) x).symm)

theorem namedA34CompletedFourthLeg_old :
    (three34Open c i).comp (namedA34ChartFourthRead c i) =
      (namedA34FourthAtlasPairRead c i).comp (openSwitchedPivot K 3 (slotBand 3 2)) := by
  apply RingHom.ext
  intro x
  change three34Open c i (nativeFourthNamedEquiv c i (residualNative c i 3 x)) =
    namedA34SpecializeFourth c i (namedA34FourthAtlasRead K (openSwitchedPivot K 3 (slotBand 3 2) x))
  exact (namedA34SpecializeFourth_read c i x).symm.trans
    (congrArg (namedA34SpecializeFourth c i) (DFunLike.congr_fun (namedA34FourthAtlasRead_open K) x).symm)

theorem namedA34CompletedThirdLeg_base :
    (two34Open c i).comp (namedA34ThirdCompletedScalar c i) = namedA34ThirdPairCompletedScalar c i :=
  RingHom.ext fun _ => rfl

theorem namedA34CompletedFourthLeg_base :
    (three34Open c i).comp (namedA34FourthCompletedScalar c i) = namedA34FourthPairCompletedScalar c i :=
  RingHom.ext fun _ => rfl

theorem namedA34CompletedSwap34_old :
    (actual_adjacent34_overlap c i).symm.toRingHom.comp (namedA34FourthAtlasPairRead c i) =
      (namedA34ThirdAtlasPairRead c i).comp (vAtlasTRing K 2 3) := by
  apply RingHom.ext
  intro x
  change (actual_adjacent34_overlap c i).symm (namedA34SpecializeFourth c i (namedA34FourthAtlasRead K x)) =
    namedA34SpecializeThird c i (namedA34ThirdAtlasRead K (vAtlasTRing K 2 3 x))
  exact (DFunLike.congr_fun (namedNativeA34_transition_square_reverse c i) (namedA34FourthAtlasRead K x)).symm.trans
    (congrArg (namedA34SpecializeThird c i) (DFunLike.congr_fun (namedA34AtlasTransition34 K) x).symm)

theorem namedA34CompletedSwap43_old :
    (actual_adjacent34_overlap c i).toRingHom.comp (namedA34ThirdAtlasPairRead c i) =
      (namedA34FourthAtlasPairRead c i).comp (vAtlasTRing K 3 2) := by
  apply RingHom.ext
  intro x
  change actual_adjacent34_overlap c i (namedA34SpecializeThird c i (namedA34ThirdAtlasRead K x)) =
    namedA34SpecializeFourth c i (namedA34FourthAtlasRead K (vAtlasTRing K 3 2 x))
  exact (DFunLike.congr_fun (namedNativeA34_transition_square c i) (namedA34ThirdAtlasRead K x)).symm.trans
    (congrArg (namedA34SpecializeFourth c i) (DFunLike.congr_fun (namedA34AtlasTransition43 K) x).symm)

theorem namedA34CompletedSwap34_base :
    (actual_adjacent34_overlap c i).symm.toRingHom.comp (namedA34FourthPairCompletedScalar c i) =
      namedA34ThirdPairCompletedScalar c i :=
  RingHom.ext fun x => (actual_adjacent34_scalars c i (vChartScalar c i x)).2

theorem namedA34CompletedSwap43_base :
    (actual_adjacent34_overlap c i).toRingHom.comp (namedA34ThirdPairCompletedScalar c i) =
      namedA34FourthPairCompletedScalar c i :=
  RingHom.ext fun x => (actual_adjacent34_scalars c i (vChartScalar c i x)).1

#print axioms namedA34CompletedThirdLeg_old
#print axioms namedA34CompletedFourthLeg_old
#print axioms namedA34CompletedThirdLeg_base
#print axioms namedA34CompletedFourthLeg_base
#print axioms namedA34CompletedSwap34_old
#print axioms namedA34CompletedSwap43_old
#print axioms namedA34CompletedSwap34_base
#print axioms namedA34CompletedSwap43_base

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMNamedA34CompletedPairReadCompatibility
