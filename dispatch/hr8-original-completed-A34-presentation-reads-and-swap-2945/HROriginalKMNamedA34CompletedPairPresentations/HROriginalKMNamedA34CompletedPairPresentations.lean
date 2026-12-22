import HROriginalKMNamedA34CompletedChartPresentations
import HROriginalKMNamedA34AtlasPairPushouts

/-! The actual ordered native A₃/A₄ overlap rings are the two
completed original pair pushouts. Their old and completed scalar
arrows are the literal atlas and native arrows, respectively. -/

open CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMNamedA34CompletedPairPresentations

open GenericDoubleRoot Weyl Singular
open OriginalRatioAmbient OriginalRatioAmbient.HROriginalKMNamedA34AtlasPairPushouts
open HROriginalKMSixArcPairPrincipal HROriginalKMNamedA34CompletedChartPresentations
open HROriginalKMOriginalCompletedChartPushoutOverWire
universe u
variable {K : Type u} [Field K] [CharZero K]
variable (c : K) (i : {z : K // z ^ 2 = -1})

def namedA34ThirdPairCompletedScalar : Local.BaseRing c →+* ThirdNextOpen c i :=
  (two34Coeff c i).comp (vChartScalar c i)

def namedA34FourthPairCompletedScalar : Local.BaseRing c →+* FourthPreviousOpen c i :=
  (three34Coeff c i).comp (vChartScalar c i)

theorem namedA34ThirdPair_completed_pushout (hV : A34OldVCompletedPushout c i) :
    IsPushout (CommRingCat.ofHom (originalSixSurfacePair K (some (2 : Fin 5)) (some (3 : Fin 5))))
      (CommRingCat.ofHom (wireToActualCompletedTarget c i.1 i.2)) (CommRingCat.ofHom (namedA34ThirdAtlasPairRead c i))
      (CommRingCat.ofHom (namedA34ThirdPairCompletedScalar c i)) := by
  have h := hV.paste_horiz (namedA34ThirdAtlasPair_isPushout c i)
  simpa only [namedA34ThirdPairCompletedScalar, ← CommRingCat.ofHom_comp] using h

theorem namedA34FourthPair_completed_pushout (hV : A34OldVCompletedPushout c i) :
    IsPushout (CommRingCat.ofHom (originalSixSurfacePair K (some (3 : Fin 5)) (some (2 : Fin 5))))
      (CommRingCat.ofHom (wireToActualCompletedTarget c i.1 i.2)) (CommRingCat.ofHom (namedA34FourthAtlasPairRead c i))
      (CommRingCat.ofHom (namedA34FourthPairCompletedScalar c i)) := by
  have h := hV.paste_horiz (namedA34FourthAtlasPair_isPushout c i)
  simpa only [namedA34FourthPairCompletedScalar, ← CommRingCat.ofHom_comp] using h

#print axioms namedA34ThirdPair_completed_pushout
#print axioms namedA34FourthPair_completed_pushout

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMNamedA34CompletedPairPresentations
