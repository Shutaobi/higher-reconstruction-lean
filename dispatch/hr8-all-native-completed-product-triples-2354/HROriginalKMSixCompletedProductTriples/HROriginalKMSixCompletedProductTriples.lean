import HROriginalKMSixCompletedPairPrincipal
import HROriginalKMProductPrincipalOpen

/-! Native triple intersections in the second base-change charts.
The two pair opens are precisely the original completed-tensor arms. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMSixCompletedProductTriples

open HROriginalKMSixArcPairPrincipal HROriginalKMSixCompletedPairPrincipal
open HROriginalKMOriginalArcChartCompletedRings HROriginalKMPrincipalRingScheme HROriginalKMProductPrincipalOpen
universe u
variable (K : Type u) [Field K] [CharZero K]
variable (a b d : Option (Fin 5)) (t i : K) (hi : i ^ 2 = -1)

abbrev originalSixCompletedTripleProductRing : Type u :=
  Localization.Away (originalSixCompletedPairFstDen K t a b i hi * originalSixCompletedPairFstDen K t a d i hi)

def originalSixCompletedTripleFstRing :
    secondCompletedArcTensor t (originalSixSurfacePair K a b) i hi →+*
      originalSixCompletedTripleProductRing K a b d t i hi :=
  namedLeftToProduct (originalSixCompletedPairFstDen K t a b i hi) (originalSixCompletedPairFstDen K t a d i hi)
    (originalSixCompletedPairFstPrincipalEquiv K t a b i hi)

def originalSixCompletedTripleSndRing :
    secondCompletedArcTensor t (originalSixSurfacePair K a d) i hi →+*
      originalSixCompletedTripleProductRing K a b d t i hi :=
  namedRightToProduct (originalSixCompletedPairFstDen K t a b i hi) (originalSixCompletedPairFstDen K t a d i hi)
    (originalSixCompletedPairFstPrincipalEquiv K t a d i hi)

theorem originalSixCompletedTripleProductPullback :
    IsPullback (exactSpecMap (originalSixCompletedTripleFstRing K a b d t i hi))
      (exactSpecMap (originalSixCompletedTripleSndRing K a b d t i hi))
      (exactSpecMap (originalSixCompletedPairFstMap K t a b i hi))
      (exactSpecMap (originalSixCompletedPairFstMap K t a d i hi)) :=
  productPrincipal_isPullback (originalSixCompletedPairFstDen K t a b i hi) (originalSixCompletedPairFstDen K t a d i hi)
    (originalSixCompletedPairFstMap K t a b i hi) (originalSixCompletedPairFstMap K t a d i hi)
    (originalSixCompletedPairFstPrincipalEquiv K t a b i hi) (originalSixCompletedPairFstPrincipalEquiv K t a d i hi)
    (RingHom.ext (originalSixCompletedPairFstPrincipalEquiv_reads K t a b i hi))
    (RingHom.ext (originalSixCompletedPairFstPrincipalEquiv_reads K t a d i hi))

#print axioms originalSixCompletedTripleProductPullback

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMSixCompletedProductTriples
