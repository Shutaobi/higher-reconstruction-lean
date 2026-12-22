import HROriginalKMSixCompletedToArc
import HROriginalKMRelativeOpenCoverCartesian

/-! The actual completed six-chart cover is the literal inverse
image of the actual first-arc six-chart cover under the descended
scheme morphism. Each component has the same fixed old and new rings. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMSixCompletedInverseAtlas

open HROriginalKMSixCompletedGlued HROriginalKMSixCompletedGlueTriple HROriginalKMSixCompletedToArc
open HROriginalKMSixArcGlued HROriginalKMSixArcGlueTriple
open HROriginalKMRelativeOpenCoverRanges HROriginalKMRelativeOpenCoverCartesian
universe u
variable (K : Type u) [Field K] [CharZero K]
variable (t i : K) (hi : i ^ 2 = -1)

def originalSixCompletedInverseAtlas :
    Data (Option (Fin 5)) (originalSixArcGlued K t) (originalSixCompletedGlued K t i hi) where
  oldChart := arcSixChart K t
  newChart := completedSixChart K t i hi
  oldIncl := originalSixArcIncl K t
  newIncl := originalSixCompletedIncl K t i hi
  oldIncl_open := originalSixArcIncl_open K t
  newIncl_open := originalSixCompletedIncl_open K t i hi
  localMap := originalSixCompletedChartToArc K t i hi
  globalMap := originalSixCompletedToArc K t i hi
  mapCommutes := originalSixCompletedToArc_reads K t i hi
  coversNew := originalSixCompletedCover K t i hi
  oldPair := arcSixPair K t
  newPair := completedSixPair K t i hi
  oldFst := arcSixF K t
  oldSnd a b := arcSixT K t a b ≫ arcSixF K t b a
  newFst := completedSixF K t i hi
  newSnd a b := completedSixT K t i hi a b ≫ completedSixF K t i hi b a
  comparePair := originalSixCompletedPairToArc K t i hi
  oldCartesian := originalSixArcPairPullbackInGlued K t
  firstPairCartesian := originalSixCompletedPairToArc_first K t i hi
  newAgrees a b := (originalSixCompletedPairPullbackInGlued K t i hi a b).w

theorem originalSixCompletedInverseAtlas_range (a : Option (Fin 5)) :
    Set.range (originalSixCompletedIncl K t i hi a).base =
      (originalSixCompletedToArc K t i hi).base ⁻¹' Set.range (originalSixArcIncl K t a).base :=
  (originalSixCompletedInverseAtlas K t i hi).inverseRange a

theorem originalSixCompletedInverseAtlas_isPullback (a : Option (Fin 5)) :
    IsPullback (originalSixCompletedIncl K t i hi a) (originalSixCompletedChartToArc K t i hi a)
      (originalSixCompletedToArc K t i hi) (originalSixArcIncl K t a) :=
  inverseCoverCartesian (originalSixCompletedInverseAtlas K t i hi) a

#print axioms originalSixCompletedInverseAtlas_range
#print axioms originalSixCompletedInverseAtlas_isPullback

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMSixCompletedInverseAtlas
