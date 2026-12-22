import HROriginalKMPublishedRawUProductClosedScalar
import HROriginalKMArcChartClosedSurj
import HROriginalKMNativeQuotientClosed

/-! Same original full U raw graph closure inside its own smaller
first-wire ambient, after both authentic base changes. This closed
embedding is the transported old quotient, not a new dense closure. -/
open AlgebraicGeometry CategoryTheory
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedRawUProductCompletedClosed
open W4Universal UniversalResidual HROriginalPublishedRawFrameCompletedSpec
open HROriginalPublishedRawUProductClosedScalar HROriginalKMArcChartClosedSurj HROriginalKMNativeQuotientClosed
open HROriginalKMOriginalArcChartCompletedRings HROriginalKMOriginalArcChartFunctor HROriginalKMPrincipalRingScheme
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)
local instance ambientBeforeWire : CommRing (FirstOriginalReciprocalRawFour K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := FirstUProduct K)
local instance ambientOverWire : CommRing (OriginalWholeUNormalizedAmbient K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := OldUChart K)
local instance denseRing : CommRing (OldVDenseU K) :=
  inferInstanceAs (CommRing (Localization.Away (gCoeff K (MvPolynomial.X none))))
local instance rawCut (f : Fin 4 → Bool) : CommRing (OriginalRawFrameClosureRing K false f) :=
  Ideal.Quotient.commRing (RingHom.ker (wholeRawSameSideBaseDense K false f))

def publishedRawUCompletedProjection (f : Fin 4 → Bool) :
    secondCompletedArcTensor c (publishedRawUProductScalar K) i hi →+*
      secondCompletedArcTensor c (publishedRawFrameWireScalar K (false, f)) i hi :=
  originalChart_secondArcMap c (publishedRawUProductScalar K) (publishedRawFrameWireScalar K (false, f))
    (originalUFirstWireProduct_closedProjection K f) (publishedRawUProductProjection_readsWire K f) i hi

theorem publishedRawUCompletedProjection_surjective (f : Fin 4 → Bool) :
    Function.Surjective (publishedRawUCompletedProjection K c i hi f) :=
  originalChart_secondArcMap_surjective c (publishedRawUProductScalar K) (publishedRawFrameWireScalar K (false, f))
    (originalUFirstWireProduct_closedProjection K f) (publishedRawUProductProjection_readsWire K f) i hi
    (publishedRawUProductProjection_surjective K f)

def publishedRawUCompletedIntoProduct (f : Fin 4 → Bool) :
    publishedRawFrameCompleted K c i hi (false, f) ⟶
      Spec (CommRingCat.of (secondCompletedArcTensor c (publishedRawUProductScalar K) i hi)) :=
  exactSpecMap (publishedRawUCompletedProjection K c i hi f)

theorem publishedRawUCompletedIntoProduct_closed (f : Fin 4 → Bool) :
    Topology.IsClosedEmbedding (publishedRawUCompletedIntoProduct K c i hi f).base :=
  nativeSpec_surjection_closed _ _ (CommRingCat.ofHom (publishedRawUCompletedProjection K c i hi f))
    (publishedRawUCompletedProjection_surjective K c i hi f)

theorem publishedRawUCompletedIntoProduct_stalk_surj (f : Fin 4 → Bool)
    (x : publishedRawFrameCompleted K c i hi (false, f)) :
    Function.Surjective ((publishedRawUCompletedIntoProduct K c i hi f).stalkMap x).hom :=
  nativeSpec_surjection_stalk _ _ (CommRingCat.ofHom (publishedRawUCompletedProjection K c i hi f))
    (publishedRawUCompletedProjection_surjective K c i hi f) x

#print axioms publishedRawUCompletedProjection_surjective
#print axioms publishedRawUCompletedIntoProduct_closed
#print axioms publishedRawUCompletedIntoProduct_stalk_surj
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedRawUProductCompletedClosed
