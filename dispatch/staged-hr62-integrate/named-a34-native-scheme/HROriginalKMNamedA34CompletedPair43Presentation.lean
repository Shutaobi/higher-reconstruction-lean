import HROriginalKMNamedA34CompletedPairWireReads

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

theorem namedA34FourthPair_completed_pushout (hV : A34OldVCompletedPushout c i) :
    IsPushout (CommRingCat.ofHom (originalSixSurfacePair K (some (3 : Fin 5)) (some (2 : Fin 5))))
      (CommRingCat.ofHom (wireToActualCompletedTarget c i.1 i.2))
      (CommRingCat.ofHom (namedA34FourthAtlasPairRead c i))
      (CommRingCat.ofHom (namedA34FourthPairCompletedScalar c i)) := by
  rw [namedA34FourthPairSurface_read, namedA34FourthPairCompletedScalar,
    CommRingCat.ofHom_comp, CommRingCat.ofHom_comp]
  exact hV.paste_horiz (namedA34FourthAtlasPair_isPushout c i)

#print axioms namedA34FourthPair_completed_pushout

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMNamedA34CompletedPairPresentations
