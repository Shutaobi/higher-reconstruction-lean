import HROriginalKMNamedA34AtlasPairPushouts
import HROriginalKMNamedA34AtlasArrows
import HROriginalKMNamedA34CompletedChartPresentations
import HROriginalKMNativeSpecPushout

/-! The two *named* A₃/A₄ overlap charts over the old ordered
atlas and the completed affine target, by ordinary Scheme pullback
pasting through the old V chart. No coercion between the tensor
pair ring and the explicit switched ring appears in the statement. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMNamedA34NativePairWirePullbacks

open GenericDoubleRoot
open OriginalRatioAmbient OriginalRatioAmbient.HROriginalKMNamedA34AtlasArrows
open OriginalRatioAmbient.HROriginalKMNamedA34SpecOpens OriginalRatioAmbient.HROriginalKMNamedA34SpecSpecialization
open OriginalRatioAmbient.HROriginalKMNamedA34AtlasPairPushouts
open OriginalRatioAmbient.HROriginalSecondVAtlasPairs OriginalRatioAmbient.HROriginalSecondPivotUnion
open UniversalResidual.HROriginalSecondPivotSpec
open W4Universal UniversalResidual W4NativeSpecialization
open HROriginalKMNativeSpecPushout HROriginalKMPrincipalRingScheme HROriginalKMSixChartSurfaceRingDiagram
open HROriginalKMNamedA34CompletedChartPresentations HROriginalKMOriginalCompletedChartPushoutOverWire
universe u
variable {K : Type u} [Field K] [CharZero K]
variable (c : K) (i : {z : K // z ^ 2 = -1})

local notation "a₃" => (some (2 : Fin 5))
local notation "a₄" => (some (3 : Fin 5))

def namedA34NativeThirdPairToCompleted : namedA34ThirdOverlap c i ⟶ Spec (CommRingCat.of (Local.BaseRing c)) :=
  exactSpecMap (two34Coeff c i) ≫ exactSpecMap (vChartScalar c i)

def namedA34NativeFourthPairToCompleted : namedA34FourthOverlap c i ⟶ Spec (CommRingCat.of (Local.BaseRing c)) :=
  exactSpecMap (three34Coeff c i) ≫ exactSpecMap (vChartScalar c i)

private theorem namedA34PairWireOld_reads34 :
    exactSpecMap (namedA34ThirdPairFromOldV (K := K)) ≫ exactSpecMap (a34OldVSurfaceRead K) =
      Spec.map (originalSixPairFstRing K a₃ a₄) ≫ Spec.map (originalSixChartScalar K a₃) := by
  have hp : exactSpecMap (namedA34ThirdPairFromOldV (K := K)) =
      vAtlasF K 2 3 ≫ pivotToV K 2 := by
    simp only [namedA34ThirdPairFromOldV, vAtlasF, pivotOpen, pivotToV, exactSpecMap,
      ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  have hs : pivotToV K 2 ≫ exactSpecMap (a34OldVSurfaceRead K) =
      Spec.map (originalSixChartScalar K a₃) := by
    calc
      _ = Spec.map (CommRingCat.ofHom ((oldToResidual K 2).comp (a34OldVSurfaceRead K))) := by
        simp only [pivotToV, exactSpecMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      _ = _ := rfl
  calc
    _ = vAtlasF K 2 3 ≫ Spec.map (originalSixChartScalar K a₃) := by rw [hp, Category.assoc, hs]
    _ = _ := rfl

private theorem namedA34PairWireOld_reads43 :
    exactSpecMap (namedA34FourthPairFromOldV (K := K)) ≫ exactSpecMap (a34OldVSurfaceRead K) =
      Spec.map (originalSixPairFstRing K a₄ a₃) ≫ Spec.map (originalSixChartScalar K a₄) := by
  have hp : exactSpecMap (namedA34FourthPairFromOldV (K := K)) =
      vAtlasF K 3 2 ≫ pivotToV K 3 := by
    simp only [namedA34FourthPairFromOldV, vAtlasF, pivotOpen, pivotToV, exactSpecMap,
      ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  have hs : pivotToV K 3 ≫ exactSpecMap (a34OldVSurfaceRead K) =
      Spec.map (originalSixChartScalar K a₄) := by
    calc
      _ = Spec.map (CommRingCat.ofHom ((oldToResidual K 3).comp (a34OldVSurfaceRead K))) := by
        simp only [pivotToV, exactSpecMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      _ = _ := rfl
  calc
    _ = vAtlasF K 3 2 ≫ Spec.map (originalSixChartScalar K a₄) := by rw [hp, Category.assoc, hs]
    _ = _ := rfl

theorem namedA34NativePair34_overWire (hV : A34OldVCompletedPushout c i) :
    IsPullback (namedA34NativeThirdPairToCompleted c i) (namedA34ThirdToAtlas c i)
      (exactSpecMap (wireToActualCompletedTarget c i.1 i.2))
      (Spec.map (originalSixPairFstRing K a₃ a₄) ≫ Spec.map (originalSixChartScalar K a₃)) := by
  have h : IsPullback (exactSpecMap (two34Coeff c i)) (namedA34ThirdToAtlas c i)
      (exactSpecMap (w4OldNative c i)) (exactSpecMap (namedA34ThirdPairFromOldV (K := K))) := by
    have hr : namedA34ThirdToAtlas c i = exactSpecMap (namedA34ThirdAtlasPairRead c i) := by
      simp only [namedA34ThirdToAtlas, namedA34PairThirdSpecialization, namedA34ThirdAtlasPairRead,
        exactSpecMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    rw [hr]
    exact nativeSpec_of_ring_pushout (namedA34ThirdAtlasPair_isPushout c i)
  rw [← namedA34PairWireOld_reads34]
  exact h.paste_horiz (nativeSpec_of_ring_pushout hV)

theorem namedA34NativePair43_overWire (hV : A34OldVCompletedPushout c i) :
    IsPullback (namedA34NativeFourthPairToCompleted c i) (namedA34FourthToAtlas c i)
      (exactSpecMap (wireToActualCompletedTarget c i.1 i.2))
      (Spec.map (originalSixPairFstRing K a₄ a₃) ≫ Spec.map (originalSixChartScalar K a₄)) := by
  have h : IsPullback (exactSpecMap (three34Coeff c i)) (namedA34FourthToAtlas c i)
      (exactSpecMap (w4OldNative c i)) (exactSpecMap (namedA34FourthPairFromOldV (K := K))) := by
    have hr : namedA34FourthToAtlas c i = exactSpecMap (namedA34FourthAtlasPairRead c i) := by
      simp only [namedA34FourthToAtlas, namedA34PairFourthSpecialization, namedA34FourthAtlasPairRead,
        exactSpecMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    rw [hr]
    exact nativeSpec_of_ring_pushout (namedA34FourthAtlasPair_isPushout c i)
  rw [← namedA34PairWireOld_reads43]
  exact h.paste_horiz (nativeSpec_of_ring_pushout hV)

#print axioms namedA34NativePair34_overWire
#print axioms namedA34NativePair43_overWire

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMNamedA34NativePairWirePullbacks
