import HROriginalKMPublishedRawCompletedDenseKernel
import HROriginalKMClosureTransportToGivenChart
import HROriginalKMPublishedCompletedRawFiveCartesian

/-! The universal affine closed comparison for the same completed
marked frame and its actual principal dense piece. It is the actual
base-changed chart, not an abstract model of a closure. -/
open AlgebraicGeometry CategoryTheory
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedCompletedAmbient
open GenericDoubleRoot Weyl Singular
open HROriginalRawFiveGenerators HROriginalKMRawAllExactPullbacks
open HROriginalPublishedRawFrameCompletedSpec
open HROriginalKMPrincipalRingScheme HROriginalKMArcSmoothCharts HROriginalKMCompletedNoetherianInput
open HigherReconstruction.D5Contact.HROriginalRegularitySemantics
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

abbrev PublishedCompletedPolynomialFrameRing (R : Type u) [CommRing R] :=
  MvPolynomial (Option (Fin 4)) R
abbrev PublishedCompletedDenseFrameRing (a : OriginalPublishedFrameIndex) :=
  Localization.Away (publishedRawCompletedDyDen K c i hi a)

abbrev publishedCompletedRawDyFrame (a : OriginalPublishedFrameIndex) : Scheme.{u} :=
  Spec (CommRingCat.of (PublishedCompletedDenseFrameRing K c i hi a))

def publishedCompletedRawDyFrameIntoChart (a : OriginalPublishedFrameIndex) :
    publishedCompletedRawDyFrame K c i hi a ⟶ publishedRawFrameCompleted K c i hi a :=
  exactPrincipalSpec (publishedRawCompletedDyDen K c i hi a)

theorem publishedCompletedRawDyFrameIntoChart_ambient (a : OriginalPublishedFrameIndex) :
    publishedCompletedRawDyFrameIntoChart K c i hi a ≫
      publishedRawCompletedChartIntoMarkedAffine K c i hi a =
      exactSpecMap (publishedCompletedRawDyDenseRead K c i hi a) := by
  simp only [publishedCompletedRawDyFrameIntoChart, publishedRawCompletedChartIntoMarkedAffine,
    publishedCompletedRawDyDenseRead, exactPrincipalSpec, exactSpecMap, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp]

theorem publishedCompletedRawDyFrame_closed_universal
    (disk : FormalDiskRegular_032C_0AFS.{u}) (poly : TwoPolynomialChartsRegular_00T7_07NF.{u})
    (tag0316 : AdicCompletionNoetherian0316.{u}) (tag07PX : G_Ring_07PX.{u})
    (tag0AH2 : RegularCompletion_0AH2.{u}) (tag07C1 : RegularBaseChange_07C1.{u})
    (tag0H7S : RegularAscends_0H7S.{u}) (tag00NP : RegularLocalDomain_00NP.{u})
    (a : OriginalPublishedFrameIndex) (I : Ideal (PublishedCompletedPolynomialFrameRing (Local.BaseRing c)))
    (g : PublishedCompletedPolynomialFrameRing (Local.BaseRing c) ⧸ I →+* PublishedCompletedDenseFrameRing K c i hi a)
    (hg : g.comp (Ideal.Quotient.mk I) = publishedCompletedRawDyDenseRead K c i hi a) :
    ∃! h : PublishedCompletedPolynomialFrameRing (Local.BaseRing c) ⧸ I →+* originalCompletedFiveChartRing K c i hi a,
      h.comp (Ideal.Quotient.mk I) = rawOriginalCompletedFiveRead K c i hi a ∧
      (algebraMap (originalCompletedFiveChartRing K c i hi a)
        (PublishedCompletedDenseFrameRing K c i hi a)).comp h = g :=
  ActualGraphCut.closedFactor_to_givenChart_unique (rawOriginalCompletedFiveRead K c i hi a)
    (algebraMap (originalCompletedFiveChartRing K c i hi a) (PublishedCompletedDenseFrameRing K c i hi a))
    (publishedCompletedRawDyDenseRead_kernel K c i hi disk poly
      tag0316 tag07PX tag0AH2 tag07C1 tag0H7S tag00NP a) I g hg

#print axioms publishedCompletedRawDyFrameIntoChart_ambient
#print axioms publishedCompletedRawDyFrame_closed_universal
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedCompletedAmbient
