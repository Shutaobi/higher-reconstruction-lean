import HROriginalKMSixCompletedPairPrincipal
import HROriginalKMPrincipalRingPullback

/-! The actual second completion restricts to the same exact pair
opens of the first arc.  This square is Cartesian over that open,
not an assertion about arbitrary affine base change in Scheme. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMSixCompletedPairNative

open HROriginalKMSixChartSurfaceRingDiagram HROriginalKMSixArcPairPrincipal HROriginalKMSixCompletedPairPrincipal
open HROriginalKMOriginalArcChartCompletedRings HROriginalKMOriginalArcChartFunctor
open HROriginalKMPrincipalRingScheme HROriginalKMPrincipalRingPullback
universe u
variable (K : Type u) [Field K] [CharZero K]
variable (c : K) (a b : Option (Fin 5)) (i : K) (hi : i ^ 2 = -1)

private theorem originalSixCompletedPairFstRingSquare :
    (firstArcToSecondArcTensor c (originalSixSurfacePair K a b) i hi).comp (originalSixArcPairFstMap K c a b) =
      (originalSixCompletedPairFstMap K c a b i hi).comp
        (firstArcToSecondArcTensor c (originalSixSurfaceWhole K a) i hi) := by
  apply RingHom.ext
  intro x
  exact (originalChart_secondArcMap_reads_first_chart c (originalSixSurfaceWhole K a)
    (originalSixSurfacePair K a b) (originalSixPairFstRing K a b).hom rfl i hi x).symm

theorem originalSixCompletedPairFstOpen :
    IsOpenImmersion (exactSpecMap (originalSixCompletedPairFstMap K c a b i hi)) :=
  exactSpec_principalOpen _ _ (originalSixCompletedPairFstPrincipalEquiv K c a b i hi)
    (RingHom.ext (originalSixCompletedPairFstPrincipalEquiv_reads K c a b i hi))

theorem originalSixCompletedPairFstPullback :
    IsPullback (exactSpecMap (originalSixCompletedPairFstMap K c a b i hi))
      (exactSpecMap (firstArcToSecondArcTensor c (originalSixSurfacePair K a b) i hi))
      (exactSpecMap (firstArcToSecondArcTensor c (originalSixSurfaceWhole K a) i hi))
      (exactSpecMap (originalSixArcPairFstMap K c a b)) :=
  principalAffine_isPullback (originalSixArcPairFstDen K c a b) (originalSixArcPairFstMap K c a b)
    (firstArcToSecondArcTensor c (originalSixSurfaceWhole K a) i hi) (originalSixCompletedPairFstMap K c a b i hi)
    (firstArcToSecondArcTensor c (originalSixSurfacePair K a b) i hi)
    (originalSixArcPairFstPrincipalEquiv K c a b) (originalSixCompletedPairFstPrincipalEquiv K c a b i hi)
    (RingHom.ext (originalSixArcPairFstPrincipalEquiv_reads K c a b))
    (RingHom.ext (originalSixCompletedPairFstPrincipalEquiv_reads K c a b i hi))
    (originalSixCompletedPairFstRingSquare K c a b i hi)

#print axioms originalSixCompletedPairFstOpen
#print axioms originalSixCompletedPairFstPullback

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMSixCompletedPairNative
