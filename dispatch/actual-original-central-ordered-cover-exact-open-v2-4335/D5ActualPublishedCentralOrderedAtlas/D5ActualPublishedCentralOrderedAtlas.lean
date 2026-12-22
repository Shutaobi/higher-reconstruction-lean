import D5ActualPublishedCompletedCentralSurface
import D5ActualOriginalFirstOrderedAtlas
import HROriginalKMRelativeOpenCoverRanges

/-! The central chart order is the original Fin 6 order. Each central
open is the inverse image of the very same published completed open
under the previously constructed actual time-zero pullback. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HigherReconstruction.D5Contact.Formal.Geometry.Affine
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalPublishedIndependentCompleted HROriginalPublishedCompletedSixAtlas HROriginalPublishedCentralCut
open HROriginalKMRelativeOpenCoverRanges
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

def nativeD5PublishedCompletedOrderedAtlas : Fin 6 → (publishedIndependentCompleted K c i hi).Opens :=
  fun a => by
    letI := publishedCompletedSixIncl_open K c i hi (nativeD5SixChartIndex a)
    exact (publishedCompletedSixIncl K c i hi (nativeD5SixChartIndex a)).opensRange

def nativeD5PublishedCentralOrderedAtlas : Fin 6 → (publishedCompletedCentralSurface K c i hi).Opens :=
  fun a => by
    letI := publishedCompletedCentralCutChart_open K c i hi (nativeD5SixChartIndex a)
    exact (publishedCompletedCentralCutChartIncl K c i hi (nativeD5SixChartIndex a)).opensRange

theorem nativeD5PublishedCentralOrderedAtlas_inverse (a : Fin 6) :
    nativeD5PublishedCentralOrderedAtlas K c i hi a =
      nativeActualInverseAtlas (publishedCompletedCentralSurface_toGraph K c i hi)
        (nativeD5PublishedCompletedOrderedAtlas K c i hi) a := by
  apply SetLike.coe_injective
  letI := publishedCompletedSixIncl_open K c i hi (nativeD5SixChartIndex a)
  exact range_real_left_pullback
    (publishedCompletedCentralCutChart_isPullback K c i hi (nativeD5SixChartIndex a))

theorem nativeD5PublishedCentralOrderedAtlas_cover :
    (⨆ a, nativeD5PublishedCentralOrderedAtlas K c i hi a) = ⊤ := by
  apply le_antisymm le_top
  intro x _
  obtain ⟨a, y, hy⟩ := publishedCompletedCentralCutChart_cover K c i hi x
  obtain ⟨b, rfl⟩ := nativeD5SixChartIndex.surjective a
  apply le_iSup (nativeD5PublishedCentralOrderedAtlas K c i hi) b
  change x ∈ Set.range (publishedCompletedCentralCutChartIncl K c i hi (nativeD5SixChartIndex b)).base
  exact ⟨y, hy⟩

#print axioms nativeD5PublishedCentralOrderedAtlas_inverse
#print axioms nativeD5PublishedCentralOrderedAtlas_cover
end HigherReconstruction.D5ActualAffine
end
