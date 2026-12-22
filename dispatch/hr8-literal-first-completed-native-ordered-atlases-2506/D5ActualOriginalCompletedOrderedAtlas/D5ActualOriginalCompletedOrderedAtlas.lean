import D5ActualOriginalFirstOrderedAtlas
import HROriginalKMSixCompletedInverseAtlas

/-! Reindex the actual completed six charts by the same Fin 6 order.
Both pullbacks preserve this literal ordered open, including the
two-step composite back to the original K–M chart. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMSixArcToOld HROriginalKMSixCompletedInverseAtlas HROriginalKMSixCompletedToArc
open HROriginalKMSixCompletedGlued HROriginalKMSixCompletedGlueTriple
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

def nativeD5CompletedSixOrderedAtlas : Fin 6 → (originalSixCompletedGlued K c i hi).Opens :=
  fun a => by
    letI := originalSixCompletedIncl_open K c i hi (nativeD5SixChartIndex a)
    exact (originalSixCompletedIncl K c i hi (nativeD5SixChartIndex a)).opensRange

theorem nativeD5CompletedSixOrderedAtlas_inverse (a : Fin 6) :
    nativeD5CompletedSixOrderedAtlas K c i hi a =
      nativeActualInverseAtlas (originalSixCompletedToArc K c i hi) (nativeD5ArcSixOrderedAtlas K c) a := by
  apply SetLike.coe_injective
  exact originalSixCompletedInverseAtlas_range K c i hi (nativeD5SixChartIndex a)

theorem nativeD5CompletedSixOrderedAtlas_inverse_twice (a : Fin 6) :
    nativeD5CompletedSixOrderedAtlas K c i hi a =
      nativeActualInverseAtlas (originalSixCompletedToArc K c i hi ≫ originalSixArcToOld K c)
        (nativeD5OriginalSixOrderedAtlas K) a :=
  (nativeD5CompletedSixOrderedAtlas_inverse K c i hi a).trans
    (congrArg ((originalSixCompletedToArc K c i hi) ⁻¹ᵁ ·) (nativeD5ArcSixOrderedAtlas_inverse K c a))

theorem nativeD5CompletedSixOrderedAtlas_cover :
    (⨆ a, nativeD5CompletedSixOrderedAtlas K c i hi a) = ⊤ := by
  apply le_antisymm le_top
  intro x _
  obtain ⟨a, y, hy⟩ := originalSixCompletedCover K c i hi x
  obtain ⟨b, rfl⟩ := nativeD5SixChartIndex.surjective a
  apply le_iSup (nativeD5CompletedSixOrderedAtlas K c i hi) b
  change x ∈ Set.range (originalSixCompletedIncl K c i hi (nativeD5SixChartIndex b)).base
  exact ⟨y, hy⟩

#print axioms nativeD5CompletedSixOrderedAtlas_inverse
#print axioms nativeD5CompletedSixOrderedAtlas_inverse_twice
#print axioms nativeD5CompletedSixOrderedAtlas_cover
end HigherReconstruction.D5ActualAffine
end
