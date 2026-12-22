import HROriginalKMNamedA34NativePairComparison
import HROriginalKMNamedA34CompletedWholeSpec
import D5GeoKMNamedNativePivot34ExactTransitionSquare

/-! Naturality of the native pullback comparisons, on the two exact
gluing projections. Each equality has two tests: the original affine
chart map and the true completed contraction map. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMNamedA34NativeCompletedArrowComparison

open OriginalRatioAmbient.HROriginalKMNamedA34SpecOpens OriginalRatioAmbient.HROriginalKMNamedA34SpecSpecialization
open OriginalRatioAmbient.HROriginalKMNamedA34AtlasArrows OriginalRatioAmbient.HROriginalSecondVAtlasPairs
open HROriginalKMSixChartSurfaceRingDiagram HROriginalKMSixPairSwapRing
open HROriginalKMPrincipalRingScheme HROriginalKMSixCompletedGlueTriple HROriginalKMSixCompletedContraction
open HROriginalKMNamedA34NativePairComparison HROriginalKMNamedA34NativePairWirePullbacks
open HROriginalKMNamedA34CompletedWholeSpec HROriginalKMSixCompletedAffineWirePullbacks HROriginalKMNamedA34CompletedChartPresentations
universe u
variable {K : Type u} [Field K] [CharZero K]
variable (c : K) (i : {z : K // z ^ 2 = -1}) (hV : A34OldVCompletedPushout c i)

local notation "a₃" => (some (2 : Fin 5))
local notation "a₄" => (some (3 : Fin 5))

local instance namedA34NativeThirdAction : DistribMulAction (ThirdPivot c i) (ThirdPivot c i) :=
  (@Semiring.toModule (ThirdPivot c i) (Ideal.Quotient.semiring (thirdPivotIdeal c i))).toDistribMulAction
local instance namedA34NativeFourthAction : DistribMulAction (FourthPivot c i) (FourthPivot c i) :=
  (@Semiring.toModule (FourthPivot c i) (Ideal.Quotient.semiring (fourthPivotIdeal c i))).toDistribMulAction

omit [CharZero K] in
private theorem nativeThirdLeg_completed :
    namedA34ThirdLeg c i ≫ exactSpecMap (namedA34ThirdCompletedScalar c i) = namedA34NativeThirdPairToCompleted c i := by
  have h : (two34Open c i).comp (namedA34ThirdCompletedScalar c i) =
      (two34Coeff c i).comp (vChartScalar c i) := RingHom.ext fun _ => rfl
  simp only [namedA34ThirdLeg, namedA34NativeThirdPairToCompleted, exactSpecMap,
    ← Spec.map_comp, ← CommRingCat.ofHom_comp, h]

omit [CharZero K] in
private theorem nativeFourthLeg_completed :
    namedA34FourthLeg c i ≫ exactSpecMap (namedA34FourthCompletedScalar c i) = namedA34NativeFourthPairToCompleted c i := by
  have h : (three34Open c i).comp (namedA34FourthCompletedScalar c i) =
      (three34Coeff c i).comp (vChartScalar c i) := RingHom.ext fun _ => rfl
  simp only [namedA34FourthLeg, namedA34NativeFourthPairToCompleted, exactSpecMap,
    ← Spec.map_comp, ← CommRingCat.ofHom_comp, h]

omit [CharZero K] in
private theorem nativeSwitch34_completed :
    (namedA34OverlapIso c i).inv ≫ namedA34NativeFourthPairToCompleted c i =
      namedA34NativeThirdPairToCompleted c i := by
  have hr : (actual_adjacent34_overlap c i).symm.toRingHom.comp (three34Coeff c i) = two34Coeff c i :=
    RingHom.ext fun x => (actual_adjacent34_scalars c i x).2
  rw [namedA34NativeFourthPairToCompleted, namedA34NativeThirdPairToCompleted, ← Category.assoc]
  have h : (namedA34OverlapIso c i).inv ≫ exactSpecMap (three34Coeff c i) = exactSpecMap (two34Coeff c i) := by
    simp only [namedA34OverlapIso_inv, exactSpecMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hr]
  rw [h]

omit [CharZero K] in
private theorem nativeSwitch43_completed :
    (namedA34OverlapIso c i).hom ≫ namedA34NativeThirdPairToCompleted c i =
      namedA34NativeFourthPairToCompleted c i := by
  have hr : (actual_adjacent34_overlap c i).toRingHom.comp (two34Coeff c i) = three34Coeff c i :=
    RingHom.ext fun x => (actual_adjacent34_scalars c i x).1
  rw [namedA34NativeFourthPairToCompleted, namedA34NativeThirdPairToCompleted, ← Category.assoc]
  have h : (namedA34OverlapIso c i).hom ≫ exactSpecMap (two34Coeff c i) = exactSpecMap (three34Coeff c i) := by
    simp only [namedA34OverlapIso_hom, exactSpecMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hr]
  rw [h]

theorem namedA34ActualPair34_first :
    (namedA34ActualPair34Iso c i hV).hom ≫ completedSixF K c i.1 i.2 a₃ a₄ =
      namedA34ThirdLeg c i ≫ (namedA34ActualThirdWholeSpecIso c i hV).hom := by
  apply (completedSixChart_overWire_isPullback K c i.1 i.2 a₃).hom_ext
  · simp only [Category.assoc, originalSixCompletedLocalContraction_fst, namedA34ActualPair34Iso_completed,
      namedA34ActualThirdWholeSpecIso_completed, nativeThirdLeg_completed]
  · have h₃ : (namedA34ActualThirdWholeSpecIso c i hV).hom ≫ completedSixChartToOld K c i.1 i.2 a₃ =
        namedA34ChartThirdSpecialization c i :=
      namedA34ActualThirdWholeSpecIso_old c i hV
    calc
      _ = ((namedA34ActualPair34Iso c i hV).hom ≫ completedSixPairToOld K c i.1 i.2 a₃ a₄) ≫
          Spec.map (originalSixPairFstRing K a₃ a₄) := by
        simp only [Category.assoc, completedSixPairToOld_fst]
      _ = namedA34ThirdLeg c i ≫ namedA34ChartThirdSpecialization c i := by
        rw [namedA34ActualPair34Iso_old]
        exact namedA34ThirdToAtlas_first c i
      _ = _ := by rw [Category.assoc, h₃]

theorem namedA34ActualPair43_first :
    (namedA34ActualPair43Iso c i hV).hom ≫ completedSixF K c i.1 i.2 a₄ a₃ =
      namedA34FourthLeg c i ≫ (namedA34ActualFourthWholeSpecIso c i hV).hom := by
  apply (completedSixChart_overWire_isPullback K c i.1 i.2 a₄).hom_ext
  · simp only [Category.assoc, originalSixCompletedLocalContraction_fst, namedA34ActualPair43Iso_completed,
      namedA34ActualFourthWholeSpecIso_completed, nativeFourthLeg_completed]
  · have h₄ : (namedA34ActualFourthWholeSpecIso c i hV).hom ≫ completedSixChartToOld K c i.1 i.2 a₄ =
        namedA34ChartFourthSpecialization c i :=
      namedA34ActualFourthWholeSpecIso_old c i hV
    calc
      _ = ((namedA34ActualPair43Iso c i hV).hom ≫ completedSixPairToOld K c i.1 i.2 a₄ a₃) ≫
          Spec.map (originalSixPairFstRing K a₄ a₃) := by
        simp only [Category.assoc, completedSixPairToOld_fst]
      _ = namedA34FourthLeg c i ≫ namedA34ChartFourthSpecialization c i := by
        rw [namedA34ActualPair43Iso_old]
        exact namedA34FourthToAtlas_first c i
      _ = _ := by rw [Category.assoc, h₄]

theorem namedA34ActualPair_swap34 :
    (namedA34ActualPair34Iso c i hV).hom ≫ completedSixT K c i.1 i.2 a₃ a₄ =
      (namedA34OverlapIso c i).inv ≫ (namedA34ActualPair43Iso c i hV).hom := by
  apply (completedSixPair_overWire_isPullback K c i.1 i.2 a₄ a₃).hom_ext
  · simp only [Category.assoc, originalSixCompletedPairContraction_swap,
      namedA34ActualPair34Iso_completed, namedA34ActualPair43Iso_completed, nativeSwitch34_completed]
  · calc
      _ = ((namedA34ActualPair34Iso c i hV).hom ≫ completedSixPairToOld K c i.1 i.2 a₃ a₄) ≫
          Spec.map (originalSixPairSwapRing K a₃ a₄) := by
        simp only [Category.assoc, completedSixPairToOld_swap]
      _ = namedA34ThirdToAtlas c i ≫ vAtlasT K 2 3 := by rw [namedA34ActualPair34Iso_old]; rfl
      _ = (namedA34OverlapIso c i).inv ≫ namedA34FourthToAtlas c i :=
        namedA34ThirdToAtlas_switch c i
      _ = _ := by rw [Category.assoc, namedA34ActualPair43Iso_old]

theorem namedA34ActualPair_swap43 :
    (namedA34ActualPair43Iso c i hV).hom ≫ completedSixT K c i.1 i.2 a₄ a₃ =
      (namedA34OverlapIso c i).hom ≫ (namedA34ActualPair34Iso c i hV).hom := by
  apply (completedSixPair_overWire_isPullback K c i.1 i.2 a₃ a₄).hom_ext
  · simp only [Category.assoc, originalSixCompletedPairContraction_swap,
      namedA34ActualPair34Iso_completed, namedA34ActualPair43Iso_completed, nativeSwitch43_completed]
  · calc
      _ = ((namedA34ActualPair43Iso c i hV).hom ≫ completedSixPairToOld K c i.1 i.2 a₄ a₃) ≫
          Spec.map (originalSixPairSwapRing K a₄ a₃) := by
        simp only [Category.assoc, completedSixPairToOld_swap]
      _ = namedA34FourthToAtlas c i ≫ vAtlasT K 3 2 := by rw [namedA34ActualPair43Iso_old]; rfl
      _ = (namedA34OverlapIso c i).hom ≫ namedA34ThirdToAtlas c i :=
        namedA34FourthToAtlas_switch c i
      _ = _ := by rw [Category.assoc, namedA34ActualPair34Iso_old]

#print axioms namedA34ActualPair34_first
#print axioms namedA34ActualPair43_first
#print axioms namedA34ActualPair_swap34
#print axioms namedA34ActualPair_swap43

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMNamedA34NativeCompletedArrowComparison
