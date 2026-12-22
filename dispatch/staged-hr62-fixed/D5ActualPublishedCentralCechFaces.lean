import D5ActualPublishedCentralPrincipalPreimage
import D5ActualCechOriginalFacesFromPrincipalAtlas
import D5ActualCechOriginalOverlapFromPrincipalAtlas

/-! Genuine End faces and zero-slot intersections on the actual
central surface. The sheaf is the supplied original pullback H; a
pointwise trivialization certifies the faces, not an independently
chosen central McKay bundle. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Affine
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HROriginalPublishedCentralCut HROriginalChartCentralCut HROriginalCompletedCentralCutsFaces HROriginalKMSixArcPairPrincipal
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

abbrev nativeD5PublishedCentralChartObject (a : Fin 6) : CommRingCat.{u} :=
  CommRingCat.of (originalCompletedCentralChartRing c (originalSixSurfaceWhole K (nativeD5SixChartIndex a)) i hi)

abbrev nativeD5PublishedCentralChartIncl (a : Fin 6) :
    Spec (nativeD5PublishedCentralChartObject K c i hi a) ⟶ publishedCompletedCentralSurface K c i hi :=
  publishedCompletedCentralCutChartIncl K c i hi (nativeD5SixChartIndex a)

instance nativeD5PublishedCentralChartIncl_open (a : Fin 6) :
    IsOpenImmersion (nativeD5PublishedCentralChartIncl K c i hi a) :=
  publishedCompletedCentralCutChart_open K c i hi (nativeD5SixChartIndex a)

abbrev nativeD5PublishedCentralPairDen (a b : Fin 6) : nativeD5PublishedCentralChartObject K c i hi a :=
  originalCompletedCentralPairFstDen K c i hi (nativeD5SixChartIndex a) (nativeD5SixChartIndex b)

variable (T : (publishedCompletedCentralSurface K c i hi).Modules)
variable (hT : ∀ a, NativeActualTPointwiseSplit T (nativeD5PublishedCentralOrderedAtlas K c i hi a))

def nativeD5PublishedCentralCechFaces :
    NativeActualCechLocalizedFaces (nativeD5PublishedCentralOrderedAtlas K c i hi) T :=
  nativeActualCechLocalizedFaces_of_principalAtlas T (nativeD5PublishedCentralOrderedAtlas K c i hi)
    (nativeD5PublishedCentralChartObject K c i hi) (nativeD5PublishedCentralChartIncl K c i hi) (fun _ => rfl)
    (nativeD5PublishedCentralPairDen K c i hi) (nativeD5PublishedCentralOrderedPair_preimage K c i hi) hT

def nativeD5PublishedCentralCechZeroOverlap (s t : Intersection 6 0) :
    NativeOriginalAtlasOverlapData T
      (nativeActualCechZeroOpen (nativeD5PublishedCentralOrderedAtlas K c i hi) s)
      (nativeActualCechZeroOpen (nativeD5PublishedCentralOrderedAtlas K c i hi) t) :=
  nativeActualCechZeroOverlap_of_principalAtlas T (nativeD5PublishedCentralOrderedAtlas K c i hi)
    (nativeD5PublishedCentralChartObject K c i hi) (nativeD5PublishedCentralChartIncl K c i hi) (fun _ => rfl)
    (nativeD5PublishedCentralPairDen K c i hi) (nativeD5PublishedCentralOrderedPair_preimage K c i hi) hT s t

#print axioms nativeD5PublishedCentralCechFaces
#print axioms nativeD5PublishedCentralCechZeroOverlap
end HigherReconstruction.D5ActualAffine
end
