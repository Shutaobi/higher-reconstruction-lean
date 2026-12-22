import HROriginalKMSixChartActualPrincipalRings
import HROriginalKMSixArcPairPrincipal
import HROriginalKMProductPrincipalOpen

/-! Ordered triples of the actual six original and first-arc charts
use on their first chart the product of the two actual pair principal
denominators. The two legs are its specified native pullback maps. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMSixProductTriples

open HROriginalKMSixChartSurfaceRingDiagram HROriginalKMSixChartActualPrincipalRings HROriginalKMSixArcPairPrincipal
open HROriginalKMOriginalArcChartCompletedRings HROriginalKMPrincipalRingScheme HROriginalKMProductPrincipalOpen
universe u
variable (K : Type u) [Field K] [CharZero K]
variable (a b d : Option (Fin 5))

abbrev originalSixTripleProductRing : Type u :=
  Localization.Away (originalSixPairFstDen K a b * originalSixPairFstDen K a d)

def originalSixTripleFstRing : originalSixPairRing K a b →+* originalSixTripleProductRing K a b d :=
  namedLeftToProduct (originalSixPairFstDen K a b) (originalSixPairFstDen K a d) (originalSixPairFstPrincipalEquiv K a b)

def originalSixTripleSndRing : originalSixPairRing K a d →+* originalSixTripleProductRing K a b d :=
  namedRightToProduct (originalSixPairFstDen K a b) (originalSixPairFstDen K a d) (originalSixPairFstPrincipalEquiv K a d)

theorem originalSixTripleProductPullback :
    IsPullback (exactSpecMap (originalSixTripleFstRing K a b d)) (exactSpecMap (originalSixTripleSndRing K a b d))
      (exactSpecMap (originalSixPairFstRing K a b).hom) (exactSpecMap (originalSixPairFstRing K a d).hom) :=
  productPrincipal_isPullback (originalSixPairFstDen K a b) (originalSixPairFstDen K a d)
    (originalSixPairFstRing K a b).hom (originalSixPairFstRing K a d).hom
    (originalSixPairFstPrincipalEquiv K a b) (originalSixPairFstPrincipalEquiv K a d)
    (RingHom.ext (originalSixPairFstPrincipalEquiv_reads K a b))
    (RingHom.ext (originalSixPairFstPrincipalEquiv_reads K a d))

variable (t : K)

abbrev originalSixArcTripleProductRing : Type u :=
  Localization.Away (originalSixArcPairFstDen K t a b * originalSixArcPairFstDen K t a d)

def originalSixArcTripleFstRing :
    firstArcTensor t (originalSixSurfacePair K a b) →+* originalSixArcTripleProductRing K a b d t :=
  namedLeftToProduct (originalSixArcPairFstDen K t a b) (originalSixArcPairFstDen K t a d)
    (originalSixArcPairFstPrincipalEquiv K t a b)

def originalSixArcTripleSndRing :
    firstArcTensor t (originalSixSurfacePair K a d) →+* originalSixArcTripleProductRing K a b d t :=
  namedRightToProduct (originalSixArcPairFstDen K t a b) (originalSixArcPairFstDen K t a d)
    (originalSixArcPairFstPrincipalEquiv K t a d)

theorem originalSixArcTripleProductPullback :
    IsPullback (exactSpecMap (originalSixArcTripleFstRing K a b d t))
      (exactSpecMap (originalSixArcTripleSndRing K a b d t))
      (exactSpecMap (originalSixArcPairFstMap K t a b)) (exactSpecMap (originalSixArcPairFstMap K t a d)) :=
  productPrincipal_isPullback (originalSixArcPairFstDen K t a b) (originalSixArcPairFstDen K t a d)
    (originalSixArcPairFstMap K t a b) (originalSixArcPairFstMap K t a d)
    (originalSixArcPairFstPrincipalEquiv K t a b) (originalSixArcPairFstPrincipalEquiv K t a d)
    (RingHom.ext (originalSixArcPairFstPrincipalEquiv_reads K t a b))
    (RingHom.ext (originalSixArcPairFstPrincipalEquiv_reads K t a d))

#print axioms originalSixTripleProductPullback
#print axioms originalSixArcTripleProductPullback

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMSixProductTriples
