import D5ActualPublishedCompletedCentralSurface
import D5ActualOriginalCompletedCentralCutsFaces
import D5ActualMonoBaseChangePairs
import HROriginalKMSpecSurjectionMono

/-! The explicit quotient of each original completed ordered pair
is the *actual* intersection of the two original central chart
inclusions. Both restrictions and the old-pair map are the named
quotient maps, not a comparison of abstract affine rings. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedCentralCut
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HigherReconstruction.D5ActualAffine
open GenericDoubleRoot Weyl Singular
open Moment.Transfer.GeometryMap.Reduction
open HROriginalKMSpecSurjectionMono HROriginalKMPrincipalRingScheme
open HROriginalPublishedCompletedSixAtlas HROriginalKMSixCompletedGlueTriple
open HROriginalKMSixArcPairPrincipal HROriginalKMSixCompletedPairPrincipal HROriginalKMSixCompletedPairSwap
open HROriginalChartCentralCut HROriginalCompletedCentralCutsFaces
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1) (a b : Option (Fin 5))

abbrev publishedCompletedCentralPairChart : Scheme.{u} :=
  Spec (CommRingCat.of (originalCompletedCentralChartRing c (originalSixSurfacePair K a b) i hi))

def publishedCompletedCentralPairLeft :
    publishedCompletedCentralPairChart K c i hi a b ⟶ publishedCompletedCentralCutChart K c i hi a :=
  exactSpecMap (originalCompletedCentralPairFst K c i hi a b)

def publishedCompletedCentralPairRight :
    publishedCompletedCentralPairChart K c i hi a b ⟶ publishedCompletedCentralCutChart K c i hi b :=
  exactSpecMap (originalCompletedCentralPairSnd K c i hi a b)

def publishedCompletedCentralPairToOld :
    publishedCompletedCentralPairChart K c i hi a b ⟶ completedSixPair K c i hi a b :=
  exactSpecMap (originalCompletedCentralChartProjection c (originalSixSurfacePair K a b) i hi)

private theorem publishedCompletedPair_reads_snd :
    completedSixT K c i hi a b ≫ completedSixF K c i hi b a =
      exactSpecMap (originalSixCompletedPairSndMap K c a b i hi) := by
  simp only [completedSixT, completedSixF, exactSpecMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    originalSixCompletedPairSwapMap_reads]

theorem publishedCompletedCentralCutPair_isPullback :
    IsPullback (publishedCompletedCentralPairLeft K c i hi a b) (publishedCompletedCentralPairRight K c i hi a b)
      (publishedCompletedCentralCutChartIncl K c i hi a) (publishedCompletedCentralCutChartIncl K c i hi b) := by
  letI : Mono (publishedCompletedCentralBaseMap K c) :=
    nativeSpec_surjection_mono (CommRingCat.ofHom (timeMap c).q) (timeMap c).onto
  have old : IsPullback (exactSpecMap (originalSixCompletedPairFstMap K c a b i hi))
      (exactSpecMap (originalSixCompletedPairSndMap K c a b i hi))
      (publishedCompletedSixIncl K c i hi a) (publishedCompletedSixIncl K c i hi b) := by
    rw [← publishedCompletedPair_reads_snd K c i hi a b]
    exact publishedCompletedSixPair_pullback K c i hi a b
  exact actualMonoBaseChange_pairs
    (publishedCompletedCentralSurface_isPullback K c i hi)
    (publishedCompletedCentralCutChart_isPullback K c i hi a)
    (publishedCompletedCentralCutChart_isPullback K c i hi b) old
    (originalCompletedCentralPairFst_isPullback K c i hi a b)
    (originalCompletedCentralPairSnd_isPullback K c i hi a b)

#print axioms publishedCompletedCentralCutPair_isPullback
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedCentralCut
end
