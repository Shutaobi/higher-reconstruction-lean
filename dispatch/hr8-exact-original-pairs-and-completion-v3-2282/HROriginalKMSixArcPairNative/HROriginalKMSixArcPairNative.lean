import HROriginalKMSixArcPairPrincipal
import HROriginalKMPrincipalRingPullback

/-! The actual first arc takes each of the 36 genuine pair-to-chart
inclusions to the inverse image of that same original open immersion. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMSixArcPairNative

open HROriginalKMSixChartSurfaceRingDiagram HROriginalKMSixChartActualPrincipalRings
open HROriginalKMSixArcPairPrincipal HROriginalKMOriginalArcChartCompletedRings HROriginalKMOriginalArcChartFunctor
open HROriginalKMPrincipalRingScheme HROriginalKMPrincipalRingPullback
universe u
variable (K : Type u) [Field K] [CharZero K]
variable (c : K) (a b : Option (Fin 5))

private theorem originalSixArcPairFstRingSquare :
    (chartToFirstArcTensor c (originalSixSurfacePair K a b)).comp (originalSixPairFstRing K a b).hom =
      (originalSixArcPairFstMap K c a b).comp (chartToFirstArcTensor c (originalSixSurfaceWhole K a)) := by
  apply RingHom.ext
  intro x
  exact (originalChart_firstArcMap_reads_chart c (originalSixSurfaceWhole K a) (originalSixSurfacePair K a b)
    (originalSixPairFstRing K a b).hom rfl x).symm

theorem originalSixArcPairFstOpen : IsOpenImmersion (exactSpecMap (originalSixArcPairFstMap K c a b)) :=
  exactSpec_principalOpen _ _ (originalSixArcPairFstPrincipalEquiv K c a b)
    (RingHom.ext (originalSixArcPairFstPrincipalEquiv_reads K c a b))

theorem originalSixArcPairFstPullback :
    IsPullback (exactSpecMap (originalSixArcPairFstMap K c a b))
      (exactSpecMap (chartToFirstArcTensor c (originalSixSurfacePair K a b)))
      (exactSpecMap (chartToFirstArcTensor c (originalSixSurfaceWhole K a)))
      (exactSpecMap (originalSixPairFstRing K a b).hom) :=
  principalAffine_isPullback (originalSixPairFstDen K a b) (originalSixPairFstRing K a b).hom
    (chartToFirstArcTensor c (originalSixSurfaceWhole K a)) (originalSixArcPairFstMap K c a b)
    (chartToFirstArcTensor c (originalSixSurfacePair K a b)) (originalSixPairFstPrincipalEquiv K a b)
    (originalSixArcPairFstPrincipalEquiv K c a b)
    (RingHom.ext (originalSixPairFstPrincipalEquiv_reads K a b))
    (RingHom.ext (originalSixArcPairFstPrincipalEquiv_reads K c a b))
    (originalSixArcPairFstRingSquare K c a b)

#print axioms originalSixArcPairFstOpen
#print axioms originalSixArcPairFstPullback

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMSixArcPairNative
