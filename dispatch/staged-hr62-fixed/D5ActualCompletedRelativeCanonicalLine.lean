import D5ActualRankOneChartLineIso
import D5ActualOriginalSixCechOverlapData

/-! A line with the compatible adjunction generators on the actual
completed six charts is trivial with these exact readings. The source
line is supplied on the same completed model: this does not construct
a shriek functor or suppose an arbitrary line is a dualizing sheaf. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMSixArcGlued HROriginalKMSixArcPairPrincipal HROriginalKMOriginalArcChartCompletedRings
open HROriginalKMSixCompletedGlued HROriginalKMSixCompletedPairPrincipal
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

abbrev nativeD5CompletedRelativeLineChartRing (a : Fin 6) : CommRingCat.{u} :=
  CommRingCat.of (secondCompletedArcTensor c (originalSixSurfaceWhole K (nativeD5SixChartIndex a)) i hi)

abbrev nativeD5CompletedRelativeLineChart (a : Fin 6) :
    Spec (nativeD5CompletedRelativeLineChartRing K c i hi a) ⟶ originalSixCompletedGlued K c i hi :=
  originalSixCompletedIncl K c i hi (nativeD5SixChartIndex a)

local instance nativeD5CompletedRelativeLineChart_open (a : Fin 6) :
    IsOpenImmersion (nativeD5CompletedRelativeLineChart K c i hi a) :=
  originalSixCompletedIncl_open K c i hi (nativeD5SixChartIndex a)

theorem nativeD5CompletedRelativeLine_trivial_on_actual_folded_atlas
    (L : (originalSixCompletedGlued K c i hi).Modules)
    (F : NativeActualRankOneChartFrames (nativeD5CompletedRelativeLineChart K c i hi) L) :
    ∃ e : nativeStructureModule (originalSixCompletedGlued K c i hi) ≅ L, ∀ a : Fin 6,
      e.hom.val.app (op (nativeD5CompletedRelativeLineChart K c i hi a).opensRange)
        (1 : chartRing (nativeD5CompletedRelativeLineChart K c i hi a).opensRange) =
      (F.coordinate a).symm (1 : chartRing (nativeD5CompletedRelativeLineChart K c i hi a).opensRange) := by
  exact nativeActualRankOneIso_of_compatibleChartFrames (nativeD5CompletedRelativeLineChart K c i hi)
    (nativeD5CompletedSixOrderedAtlas_cover K c i hi) L F

#print axioms nativeD5CompletedRelativeLine_trivial_on_actual_folded_atlas
end HigherReconstruction.D5ActualAffine
end
