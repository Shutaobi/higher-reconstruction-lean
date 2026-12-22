import D5ActualIndependentOldZeroCartanCover
import D5ActualWholeCentralOldZeroComparison
import D5ActualPublishedCentralOrderedAtlas
import D5ActualAtlasFiniteIntersectionPreimage

/-! The actual central Čech atlas is the inverse of the same old
ordered opens along both genuine paths. This compares the named
opens and their finite intersections, not just underlying sections
of some new affine atlas. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open HigherReconstruction.D5Contact.Formal.Geometry.Affine
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMIndependentOldRawAtlas HROriginalKMCompletedAffineOverIndependentOld
open HROriginalPublishedIndependentArc HROriginalPublishedIndependentCompleted
open HROriginalPublishedCompletedSixAtlas HROriginalPublishedCentralCut HROriginalKMRelativeOpenCoverRanges
universe u
variable (K : Type u) [Field K] [CharZero K]

def nativeD5IndependentOldOrderedAtlas : Fin 6 → (independentOldRawScheme K).Opens :=
  fun a => by
    letI := independentOldWireSixIncl_open K (nativeD5SixChartIndex a)
    exact (independentOldWireSixIncl K (nativeD5SixChartIndex a)).opensRange

def nativeD5IndependentOldZeroOrderedAtlas : Fin 6 → (independentOldZeroCartanScheme K).Opens :=
  fun a => by
    letI := independentOldZeroCartanChartIncl_open K (nativeD5SixChartIndex a)
    exact (independentOldZeroCartanChartIncl K (nativeD5SixChartIndex a)).opensRange

theorem nativeD5IndependentOldZeroOrderedAtlas_inverse (a : Fin 6) :
    nativeD5IndependentOldZeroOrderedAtlas K a =
      (independentOldZeroCartanToOld K) ⁻¹ᵁ (nativeD5IndependentOldOrderedAtlas K a) := by
  apply SetLike.coe_injective
  letI := independentOldWireSixIncl_open K (nativeD5SixChartIndex a)
  exact range_real_left_pullback (independentOldZeroCartanChartIncl_isPullback K (nativeD5SixChartIndex a))

variable (c i : K) (hi : i ^ 2 = -1)

theorem nativeD5PublishedCompletedOrderedAtlas_old_inverse (a : Fin 6) :
    nativeD5PublishedCompletedOrderedAtlas K c i hi a =
      (publishedIndependentCompletedToArc K c i hi ≫ publishedIndependentArcToOld K c i hi) ⁻¹ᵁ
        (nativeD5IndependentOldOrderedAtlas K a) := by
  apply SetLike.coe_injective
  letI : IsOpenImmersion (independentOldWireSixIncl K (nativeD5SixChartIndex a)) :=
    independentOldWireSixIncl_open K (nativeD5SixChartIndex a)
  letI : IsOpenImmersion (originalSixChartIntoIndependentOld K (nativeD5SixChartIndex a)) :=
    independentOldWireSixIncl_open K (nativeD5SixChartIndex a)
  exact range_real_left_pullback (publishedCompletedSixIncl_old_pullback K c i hi (nativeD5SixChartIndex a))

theorem nativeD5PublishedCentralOrderedAtlas_old_inverse (a : Fin 6) :
    nativeD5PublishedCentralOrderedAtlas K c i hi a =
      (publishedWholeCentralToOld K c i hi) ⁻¹ᵁ (nativeD5IndependentOldOrderedAtlas K a) := by
  rw [nativeD5PublishedCentralOrderedAtlas_inverse]
  change (publishedCompletedCentralSurface_toGraph K c i hi) ⁻¹ᵁ
    (nativeD5PublishedCompletedOrderedAtlas K c i hi a) = _
  rw [nativeD5PublishedCompletedOrderedAtlas_old_inverse]
  rfl

theorem nativeD5PublishedCentralOrderedAtlas_oldZero_inverse (a : Fin 6) :
    nativeD5PublishedCentralOrderedAtlas K c i hi a =
      (publishedWholeCentralToOldZero K c i hi) ⁻¹ᵁ (nativeD5IndependentOldZeroOrderedAtlas K a) := by
  rw [nativeD5IndependentOldZeroOrderedAtlas_inverse, nativeD5PublishedCentralOrderedAtlas_old_inverse]
  change (publishedWholeCentralToOld K c i hi) ⁻¹ᵁ (nativeD5IndependentOldOrderedAtlas K a) =
    (publishedWholeCentralToOldZero K c i hi ≫ independentOldZeroCartanToOld K) ⁻¹ᵁ
      (nativeD5IndependentOldOrderedAtlas K a)
  rw [publishedWholeCentralToOldZero_reads_old]

theorem nativeD5PublishedCentralIntersection_old_inverse (s : Finset (Fin 6)) :
    nativeAtlasFiniteIntersection (nativeD5PublishedCentralOrderedAtlas K c i hi) s =
      (publishedWholeCentralToOld K c i hi) ⁻¹ᵁ (nativeAtlasFiniteIntersection (nativeD5IndependentOldOrderedAtlas K) s) := by
  rw [nativeAtlasFiniteIntersection_preimage]
  exact congrArg (fun A => nativeAtlasFiniteIntersection A s)
    (funext (nativeD5PublishedCentralOrderedAtlas_old_inverse K c i hi))

theorem nativeD5PublishedCentralIntersection_oldZero_inverse (s : Finset (Fin 6)) :
    nativeAtlasFiniteIntersection (nativeD5PublishedCentralOrderedAtlas K c i hi) s =
      (publishedWholeCentralToOldZero K c i hi) ⁻¹ᵁ
        (nativeAtlasFiniteIntersection (nativeD5IndependentOldZeroOrderedAtlas K) s) := by
  rw [nativeAtlasFiniteIntersection_preimage]
  exact congrArg (fun A => nativeAtlasFiniteIntersection A s)
    (funext (nativeD5PublishedCentralOrderedAtlas_oldZero_inverse K c i hi))

#print axioms nativeD5IndependentOldZeroOrderedAtlas_inverse
#print axioms nativeD5PublishedCompletedOrderedAtlas_old_inverse
#print axioms nativeD5PublishedCentralOrderedAtlas_old_inverse
#print axioms nativeD5PublishedCentralOrderedAtlas_oldZero_inverse
#print axioms nativeD5PublishedCentralIntersection_old_inverse
#print axioms nativeD5PublishedCentralIntersection_oldZero_inverse
end HigherReconstruction.D5ActualAffine
end
