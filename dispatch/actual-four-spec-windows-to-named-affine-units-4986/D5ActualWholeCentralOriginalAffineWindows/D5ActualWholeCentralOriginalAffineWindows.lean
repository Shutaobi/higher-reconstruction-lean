import D5ActualIndependentOldFiniteSpec
import D5ActualRelativeAffineStacks01SDApplicability
import D5ActualPublishedCentralSameOriginalAtlas
import HROriginalKMPublishedIndependentCompleted

/-! Consume the *actual* four Cartesian Spec-base arrows needed
for the whole-central comparison of one original bundle. Starting
from each literal old affine intersection, the single named 01SD
law yields the six-chart images in each prescribed geometry. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMIndependentOldRawAtlas HROriginalPublishedCentralCut
open HROriginalPublishedIndependentCompleted HROriginalPublishedIndependentArc
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)
variable (A : NativeActualStacks01SDAffineBaseChange)
variable (s : Finset (Fin 6)) (hs : s.Nonempty)

def nativeD5OldZeroInverseFiniteSpec :
    NativeActualSpecOpenPresentation ((independentOldZeroCartanToOld K) ⁻¹ᵁ
      nativeAtlasFiniteIntersection (nativeD5IndependentOldOrderedAtlas K) s) :=
  A.onSpecSquare _ _ _ _ (independentOldZeroCartan_isPullback K) _
    (nativeD5IndependentOldFiniteSpec K s hs)

def nativeD5CompletedInverseOriginalFiniteSpec :
    NativeActualSpecOpenPresentation
      ((publishedIndependentCompletedToArc K c i hi ≫ publishedIndependentArcToOld K c i hi) ⁻¹ᵁ
        nativeAtlasFiniteIntersection (nativeD5IndependentOldOrderedAtlas K) s) :=
  A.onSpecSquare _ _ _ _ (publishedIndependentCompleted_overWire_isPullback K c i hi) _
    (nativeD5IndependentOldFiniteSpec K s hs)

def nativeD5WholeCentralViaOldZeroFiniteSpec :
    NativeActualSpecOpenPresentation
      ((publishedWholeCentralToOldZero K c i hi) ⁻¹ᵁ ((independentOldZeroCartanToOld K) ⁻¹ᵁ
        nativeAtlasFiniteIntersection (nativeD5IndependentOldOrderedAtlas K) s)) :=
  A.onSpecSquare _ _ _ _ (publishedWholeCentral_oldZero_isPullback K c i hi) _
    (nativeD5OldZeroInverseFiniteSpec K A s hs)

def nativeD5WholeCentralViaTimeFiniteSpec :
    NativeActualSpecOpenPresentation
      ((publishedCompletedCentralSurface_toGraph K c i hi) ⁻¹ᵁ
        ((publishedIndependentCompletedToArc K c i hi ≫ publishedIndependentArcToOld K c i hi) ⁻¹ᵁ
          nativeAtlasFiniteIntersection (nativeD5IndependentOldOrderedAtlas K) s)) :=
  A.onSpecSquare _ _ _ _ (publishedCompletedCentralSurface_isPullback K c i hi) _
    (nativeD5CompletedInverseOriginalFiniteSpec K c i hi A s hs)

#print axioms nativeD5OldZeroInverseFiniteSpec
#print axioms nativeD5CompletedInverseOriginalFiniteSpec
#print axioms nativeD5WholeCentralViaOldZeroFiniteSpec
#print axioms nativeD5WholeCentralViaTimeFiniteSpec
end HigherReconstruction.D5ActualAffine
end
