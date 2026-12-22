import HROriginalKMRegularSpecStalk
import HROriginalKMActualNamedSixCompletedRegularity
import HROriginalKMPublishedCompletedSixAtlas

/-! For every point on the separately constructed, literal published
completed scheme, use its proved six-chart open cover to get its true
regular local ring. No premise about a substitute scheme, a smaller
open of a chart, or the scheme-theoretic closed fibre is used. The
displayed inputs are the named standard commutative algebra results. -/
open CategoryTheory AlgebraicGeometry
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedCompletedSixAtlas
open HROriginalPublishedIndependentCompleted
open HROriginalKMSixCompletedGlueTriple HROriginalKMSixArcPairPrincipal
open HROriginalKMOriginalArcChartCompletedRings HROriginalKMArcSmoothCharts
open HROriginalKMCompletedNoetherianInput
open HigherReconstruction.D5Contact.HROriginalRegularitySemantics
universe u

variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

theorem publishedIndependentCompleted_regularAt_every_point
    (disk : FormalDiskRegular_032C_0AFS.{u})
    (poly : TwoPolynomialChartsRegular_00T7_07NF.{u})
    (tag0316 : AdicCompletionNoetherian0316.{u})
    (tag07PX : G_Ring_07PX.{u}) (tag0AH2 : RegularCompletion_0AH2.{u})
    (tag07C1 : RegularBaseChange_07C1.{u}) (tag0H7S : RegularAscends_0H7S.{u})
    (x : publishedIndependentCompleted K c i hi) :
    SchemeRegularStalkAt (publishedIndependentCompleted K c i hi) x := by
  obtain ⟨a, y, hy⟩ := publishedCompletedSixCover_points K c i hi x
  let R := CommRingCat.of (secondCompletedArcTensor c (originalSixSurfaceWhole K a) i hi)
  have hR : RegularRing R :=
    actualNamedSixCompletedChart_regular_of_namedInputs K c i hi disk poly tag0316
      tag07PX tag0AH2 tag07C1 tag0H7S a
  have hyreg : SchemeRegularStalkAt (completedSixChart K c i hi a) y :=
    regularActualSpecStalk R y hR
  let f := publishedCompletedSixIncl K c i hi a
  letI : IsOpenImmersion f := publishedCompletedSixIncl_open K c i hi a
  have hreg : SchemeRegularStalkAt (publishedIndependentCompleted K c i hi) (f.base y) :=
    regularActualStalk_along_open f y hyreg
  exact hy ▸ hreg

#print axioms publishedIndependentCompleted_regularAt_every_point
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedCompletedSixAtlas
