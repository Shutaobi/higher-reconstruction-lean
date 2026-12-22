import HROriginalKMPublishedCompletedAmbientLocalAtlas
import HROriginalKMNativeBaseChangeAtlasCartesian

/-! The actual original projective product pulled to the actual
completion base. This is the glued scheme of the 32 completed charts,
with projection reads to the old product and to the named completion,
and the proven categorical pullback, not a second candidate model. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedCompletedAmbient
open HROriginalKMNativeBaseChangeAtlas HROriginalKMOriginalRawAmbientGlue
open HROriginalKMOriginalRawAmbientOpenRanges HROriginalKMOriginalRawAmbientOverPolynomial
open HROriginalKMOriginalRawGraphGlobalClosed HROriginalKMRawAllExactPullbacks
open HROriginalPublishedCompletedOverPolynomial HROriginalKMMarkedAffineProduct HROriginalRawAmbientFiveFactor
open GenericDoubleRoot Weyl Singular
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

abbrev completedOriginalAmbient : Scheme.{u} :=
  nativeBaseChanged (completedOriginalAmbientChartData K c i hi)

abbrev completedOriginalAmbientToOld : completedOriginalAmbient K c i hi ⟶ literalOriginalRawAmbient K :=
  nativeBaseChangeToOld (completedOriginalAmbientChartData K c i hi)

abbrev completedOriginalAmbientToBase :
    completedOriginalAmbient K c i hi ⟶ Spec (CommRingCat.of (Local.BaseRing c)) :=
  nativeBaseChangeToBase (completedOriginalAmbientChartData K c i hi)

abbrev completedOriginalAmbientIncl (a : OriginalPublishedFrameIndex) :
    completedAmbientLocal K c ⟶ completedOriginalAmbient K c i hi :=
  nativeBaseChangeChartIncl (completedOriginalAmbientChartData K c i hi) a

abbrev completedOriginalAmbientCover : Scheme.OpenCover.{0} (completedOriginalAmbient K c i hi) :=
  nativeBaseChangeOpenCover (completedOriginalAmbientChartData K c i hi)

theorem completedOriginalAmbient_isPullback :
    IsPullback (completedOriginalAmbientToOld K c i hi) (completedOriginalAmbientToBase K c i hi)
      (originalRawAmbientToPolynomial K) (publishedCompletionToOriginalPolynomial K c i hi) :=
  nativeBaseChange_isPullback (completedOriginalAmbientChartData K c i hi)

theorem completedOriginalAmbientIncl_reads_old (a : OriginalPublishedFrameIndex) :
    completedOriginalAmbientIncl K c i hi a ≫ completedOriginalAmbientToOld K c i hi =
      completedAmbientLocalToOld K c i hi ≫ (literalOriginalAmbientOpenCover K).f a :=
  nativeBaseChangeToOld_reads (completedOriginalAmbientChartData K c i hi) a

theorem completedOriginalAmbientIncl_reads_base (a : OriginalPublishedFrameIndex) :
    completedOriginalAmbientIncl K c i hi a ≫ completedOriginalAmbientToBase K c i hi =
      markedAffineToBase (Local.BaseRing c) P1Slot :=
  nativeBaseChangeToBase_reads (completedOriginalAmbientChartData K c i hi) a

theorem completedOriginalAmbientIncl_cartesian (a : OriginalPublishedFrameIndex) :
    IsPullback (completedOriginalAmbientIncl K c i hi a) (completedAmbientLocalToOld K c i hi)
      (completedOriginalAmbientToOld K c i hi) ((literalOriginalAmbientOpenCover K).f a) :=
  nativeBaseChangeChart_actualPullback (completedOriginalAmbientChartData K c i hi) a

#print axioms completedOriginalAmbient_isPullback
#print axioms completedOriginalAmbientIncl_reads_old
#print axioms completedOriginalAmbientIncl_reads_base
#print axioms completedOriginalAmbientIncl_cartesian

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedCompletedAmbient
