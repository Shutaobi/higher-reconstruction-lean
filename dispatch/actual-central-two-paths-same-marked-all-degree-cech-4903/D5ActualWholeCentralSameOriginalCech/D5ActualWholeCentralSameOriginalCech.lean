import D5ActualPublishedCentralSameOriginalAtlas
import D5ActualWholeCentralSameOriginalChartComparison
import D5ActualSameOriginalCechSigned

/-! Actual whole time-zero surface after both constructions.
The same original U on the independent old raw model gives the
End comparison on every genuine finite intersection. The
geometric pullback and the affine extension of scalars are used
on their original ordered opens, not on a substituted cover. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HROriginalKMIndependentOldRawAtlas HROriginalPublishedCentralCut
open HROriginalPublishedIndependentCompleted HROriginalPublishedIndependentArc
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)
variable {U : (independentOldRawScheme K).Modules}
variable {U₀ : (independentOldZeroCartanScheme K).Modules}
variable {T : (publishedIndependentCompleted K c i hi).Modules}
variable {V₀ Vt : (publishedCompletedCentralSurface K c i hi).Modules}

structure NativeD5WholeCentralSameOriginalUnits where
  oldZero : NativeActualRelativeSectionUnit (independentOldZeroCartanToOld K) U U₀
  zeroToCentral : NativeActualRelativeSectionUnit (publishedWholeCentralToOldZero K c i hi) U₀ V₀
  oldToCompleted : NativeActualRelativeSectionUnit
    (publishedIndependentCompletedToArc K c i hi ≫ publishedIndependentArcToOld K c i hi) U T
  completedToCentral : NativeActualRelativeSectionUnit (publishedCompletedCentralSurface_toGraph K c i hi) T Vt
  oldZero_affine : ∀ (s : Finset (Fin 6)), s.Nonempty →
    oldZero.IsActualAffineBaseChange (nativeAtlasFiniteIntersection (nativeD5IndependentOldOrderedAtlas K) s)
  zeroToCentral_affine : ∀ (s : Finset (Fin 6)), s.Nonempty →
    zeroToCentral.IsActualAffineBaseChange ((independentOldZeroCartanToOld K) ⁻¹ᵁ
      (nativeAtlasFiniteIntersection (nativeD5IndependentOldOrderedAtlas K) s))
  oldToCompleted_affine : ∀ (s : Finset (Fin 6)), s.Nonempty →
    oldToCompleted.IsActualAffineBaseChange (nativeAtlasFiniteIntersection (nativeD5IndependentOldOrderedAtlas K) s)
  completedToCentral_affine : ∀ (s : Finset (Fin 6)), s.Nonempty →
    completedToCentral.IsActualAffineBaseChange
      ((publishedIndependentCompletedToArc K c i hi ≫ publishedIndependentArcToOld K c i hi) ⁻¹ᵁ
        (nativeAtlasFiniteIntersection (nativeD5IndependentOldOrderedAtlas K) s))

namespace NativeD5WholeCentralSameOriginalUnits
variable {K c i hi}
variable (P : NativeD5WholeCentralSameOriginalUnits K c i hi
  (U := U) (U₀ := U₀) (T := T) (V₀ := V₀) (Vt := Vt))

def asCechComparison :
    NativeActualSameOriginalCechComparison (nativeD5IndependentOldOrderedAtlas K)
      (nativeD5PublishedCentralOrderedAtlas K c i hi)
      (nativeD5WholeCentralUnitViaOriginalZero K c i hi P.oldZero P.zeroToCentral)
      (nativeD5WholeCentralUnitViaLiteralTime K c i hi P.oldToCompleted P.completedToCentral) where
  same s := (nativeD5PublishedCentralIntersection_old_inverse K c i hi s).symm
  first s hs := nativeD5WholeCentralOriginalZero_affine K c i hi
    (nativeAtlasFiniteIntersection (nativeD5IndependentOldOrderedAtlas K) s)
    P.oldZero P.zeroToCentral (P.oldZero_affine s hs) (P.zeroToCentral_affine s hs)
  second s hs := nativeD5WholeCentralLiteralTime_affine K c i hi
    (nativeAtlasFiniteIntersection (nativeD5IndependentOldOrderedAtlas K) s)
    P.oldToCompleted P.completedToCentral (P.oldToCompleted_affine s hs) (P.completedToCentral_affine s hs)

variable {B : Type u} [CommRing B]
variable (a : B →+* chartRing (⊤ : (publishedCompletedCentralSurface K c i hi).Opens))

theorem originalEnd_signed_commute
    (Q₀ : NativeActualCechLocalizedFaces (nativeD5PublishedCentralOrderedAtlas K c i hi) V₀)
    (Qt : NativeActualCechLocalizedFaces (nativeD5PublishedCentralOrderedAtlas K c i hi) Vt)
    (n : ℕ) (x : Slots (NativeActualCechEndSlot (nativeD5PublishedCentralOrderedAtlas K c i hi) V₀) n) :
    Qt.signedEndDelta a n (P.asCechComparison.degreeLinear a n x) =
      P.asCechComparison.degreeLinear a (n+1) (Q₀.signedEndDelta a n x) :=
  P.asCechComparison.degreeLinear_signed_commute a Q₀ Qt n x

#print axioms asCechComparison
#print axioms originalEnd_signed_commute
end NativeD5WholeCentralSameOriginalUnits
end HigherReconstruction.D5ActualAffine
end
