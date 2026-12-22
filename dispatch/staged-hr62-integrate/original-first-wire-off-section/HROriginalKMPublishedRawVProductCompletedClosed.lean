import HROriginalKMPublishedRawVProductClosedScalar
import HROriginalKMArcChartClosedSurj
import HROriginalKMNativeQuotientClosed

/-! Same original full V raw graph closure inside its own smaller
first-wire ambient, after both authentic base changes. This closed
embedding is the transported old quotient, not a new dense closure. -/
open AlgebraicGeometry CategoryTheory
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedRawVProductCompletedClosed
open W4Universal UniversalResidual HROriginalPublishedRawFrameCompletedSpec
open HROriginalPublishedRawVProductClosedScalar HROriginalKMArcChartClosedSurj HROriginalKMNativeQuotientClosed
open HROriginalKMOriginalArcChartCompletedRings HROriginalKMOriginalArcChartFunctor HROriginalKMPrincipalRingScheme
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)
local instance ambientBeforeWire : CommRing (FirstOriginalReciprocalRawFour K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := FirstUProduct K)
local instance ambientOverWire : CommRing (ResidualAmbient K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := OldVChart K)
local instance denseRing : CommRing (OldVDenseU K) :=
  inferInstanceAs (CommRing (Localization.Away (gCoeff K (MvPolynomial.X none))))
local instance rawCut (f : Fin 4 → Bool) : CommRing (OriginalRawFrameClosureRing K true f) :=
  Ideal.Quotient.commRing (RingHom.ker (wholeRawSameSideBaseDense K true f))

def publishedRawVCompletedProjection (f : Fin 4 → Bool) :
    secondCompletedArcTensor c (publishedRawVProductScalar K) i hi →+*
      secondCompletedArcTensor c (publishedRawFrameWireScalar K (true, f)) i hi :=
  originalChart_secondArcMap c (publishedRawVProductScalar K) (publishedRawFrameWireScalar K (true, f))
    (originalVFirstWireProduct_closedProjection K f) (publishedRawVProductProjection_readsWire K f) i hi

theorem publishedRawVCompletedProjection_surjective (f : Fin 4 → Bool) :
    Function.Surjective (publishedRawVCompletedProjection K c i hi f) :=
  originalChart_secondArcMap_surjective c (publishedRawVProductScalar K) (publishedRawFrameWireScalar K (true, f))
    (originalVFirstWireProduct_closedProjection K f) (publishedRawVProductProjection_readsWire K f) i hi
    (publishedRawVProductProjection_surjective K f)

def publishedRawVCompletedIntoProduct (f : Fin 4 → Bool) :
    publishedRawFrameCompleted K c i hi (true, f) ⟶
      Spec (CommRingCat.of (secondCompletedArcTensor c (publishedRawVProductScalar K) i hi)) :=
  exactSpecMap (publishedRawVCompletedProjection K c i hi f)

theorem publishedRawVCompletedIntoProduct_closed (f : Fin 4 → Bool) :
    Topology.IsClosedEmbedding (publishedRawVCompletedIntoProduct K c i hi f).base :=
  nativeSpec_surjection_closed _ _ (CommRingCat.ofHom (publishedRawVCompletedProjection K c i hi f))
    (publishedRawVCompletedProjection_surjective K c i hi f)

theorem publishedRawVCompletedIntoProduct_stalk_surj (f : Fin 4 → Bool)
    (x : publishedRawFrameCompleted K c i hi (true, f)) :
    Function.Surjective ((publishedRawVCompletedIntoProduct K c i hi f).stalkMap x).hom :=
  nativeSpec_surjection_stalk _ _ (CommRingCat.ofHom (publishedRawVCompletedProjection K c i hi f))
    (publishedRawVCompletedProjection_surjective K c i hi f) x

#print axioms publishedRawVCompletedProjection_surjective
#print axioms publishedRawVCompletedIntoProduct_closed
#print axioms publishedRawVCompletedIntoProduct_stalk_surj
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedRawVProductCompletedClosed
