import D5ActualPublishedCentralFaceRingSquares
import D5ActualPublishedCentralCechFaces
import D5ActualCechPullbackFromAffineUnit

/-! The actual same-sheaf central-cut fixture uses precisely the
canonical unit of the supplied original locally free pullback. The
structure-ring squares on all nonempty faces are proved here from
the genuine t=0 charts, not further assumed with section data. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HROriginalPublishedIndependentCompleted HROriginalPublishedCentralCut Moment.Transfer.GeometryMap.Reduction
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

theorem nativeD5PublishedCentralOrderedAtlas_eq_inverse :
    nativeD5PublishedCentralOrderedAtlas K c i hi =
      nativeActualInverseAtlas (publishedCompletedCentralSurface_toGraph K c i hi)
        (nativeD5PublishedCompletedOrderedAtlas K c i hi) :=
  funext (nativeD5PublishedCentralOrderedAtlas_inverse K c i hi)

def nativeD5PublishedCentralInverseCechFaces
    (T' : (publishedCompletedCentralSurface K c i hi).Modules)
    (hT' : ∀ a, NativeActualTPointwiseSplit T' (nativeD5PublishedCentralOrderedAtlas K c i hi a)) :
    NativeActualCechLocalizedFaces
      (nativeActualInverseAtlas (publishedCompletedCentralSurface_toGraph K c i hi)
        (nativeD5PublishedCompletedOrderedAtlas K c i hi)) T' :=
  nativeD5PublishedCentralOrderedAtlas_eq_inverse K c i hi ▸ nativeD5PublishedCentralCechFaces K c i hi T' hT'

theorem nativeD5PublishedCentralInverseCechCover :
    (⨆ a, nativeActualInverseAtlas (publishedCompletedCentralSurface_toGraph K c i hi)
        (nativeD5PublishedCompletedOrderedAtlas K c i hi) a) = ⊤ :=
  nativeD5PublishedCentralOrderedAtlas_eq_inverse K c i hi ▸ nativeD5PublishedCentralOrderedAtlas_cover K c i hi

def nativeD5PublishedCentralInverseZeroOverlap
    (T' : (publishedCompletedCentralSurface K c i hi).Modules)
    (hT' : ∀ a, NativeActualTPointwiseSplit T' (nativeD5PublishedCentralOrderedAtlas K c i hi a))
    (s t : Intersection 6 0) :
    NativeOriginalAtlasOverlapData T'
      (nativeActualCechZeroOpen (nativeActualInverseAtlas (publishedCompletedCentralSurface_toGraph K c i hi)
        (nativeD5PublishedCompletedOrderedAtlas K c i hi)) s)
      (nativeActualCechZeroOpen (nativeActualInverseAtlas (publishedCompletedCentralSurface_toGraph K c i hi)
        (nativeD5PublishedCompletedOrderedAtlas K c i hi)) t) :=
  nativeD5PublishedCentralOrderedAtlas_eq_inverse K c i hi ▸
    nativeD5PublishedCentralCechZeroOverlap K c i hi T' hT' s t

def nativeD5PublishedCentralSameBundleCech
    (T : (publishedIndependentCompleted K c i hi).Modules)
    (T' : (publishedCompletedCentralSurface K c i hi).Modules)
    (η : NativeActualRelativeSectionUnit (publishedCompletedCentralSurface_toGraph K c i hi) T T')
    (readSection : ∀ (s : Finset (Fin 6)), s.Nonempty →
      η.IsActualAffineBaseChange (nativeAtlasFiniteIntersection (nativeD5PublishedCompletedOrderedAtlas K c i hi) s)) :
    letI : Algebra (Local.BaseRing c) (centralRing K) := nativeD5PublishedCentralScalarAlgebra K c
    NativeActualCechPullbackData (publishedCompletedCentralSurface_toGraph K c i hi)
      (nativeD5PublishedCompletedOrderedAtlas K c i hi) T T'
      (nativeActualContractionGammaHom (publishedIndependentCompletedContraction K c i hi))
      (nativeActualContractionGammaHom (publishedCompletedCentralSurface_toCentral K c i hi)) := by
  letI : Algebra (Local.BaseRing c) (centralRing K) := nativeD5PublishedCentralScalarAlgebra K c
  exact NativeActualCechPullbackData.ofAffineUnit η readSection (nativeD5PublishedCentralFaceRingSquare K c i hi)

#print axioms nativeD5PublishedCentralInverseCechFaces
#print axioms nativeD5PublishedCentralInverseCechCover
#print axioms nativeD5PublishedCentralInverseZeroOverlap
#print axioms nativeD5PublishedCentralSameBundleCech
end HigherReconstruction.D5ActualAffine
end
