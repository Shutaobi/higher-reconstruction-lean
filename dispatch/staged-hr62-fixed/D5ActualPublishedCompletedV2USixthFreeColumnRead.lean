import D5ActualPublishedCompletedCechFaces
import D5ActualLocalFreeColumnFaces

/-! Evaluation at the given original free unit commutes with the first
specified mixed face of the actual published completed six-chart atlas.
The index equivalence gives the literal V₂ pivot and the literal sixth U,
not a separately chosen atlas or an argument only for global End. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalPublishedIndependentCompleted
universe u

abbrev nativeD5PublishedCompletedV2ColumnSlot : Finset (Fin 6) :=
  {nativeD5SixChartIndex.symm (some (2 : Fin 5))}

abbrev nativeD5PublishedCompletedV2USixthColumnSlot : Finset (Fin 6) :=
  insert (nativeD5SixChartIndex.symm none) nativeD5PublishedCompletedV2ColumnSlot

private theorem nativeD5PublishedCompletedV2ColumnSlot_nonempty :
    nativeD5PublishedCompletedV2ColumnSlot.Nonempty :=
  ⟨nativeD5SixChartIndex.symm (some (2 : Fin 5)), Finset.mem_singleton_self _⟩

private theorem nativeD5PublishedCompletedV2ColumnSlot_subset :
    nativeD5PublishedCompletedV2ColumnSlot ⊆ nativeD5PublishedCompletedV2USixthColumnSlot := by
  intro a ha
  exact Finset.mem_insert_of_mem ha

variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

theorem nativeD5PublishedCompletedV2USixth_freeColumnRead
    (T : (publishedIndependentCompleted K c i hi).Modules)
    (hT : ∀ a, NativeActualTPointwiseSplit T (nativeD5PublishedCompletedOrderedAtlas K c i hi a))
    (j : nativeStructureModule (publishedIndependentCompleted K c i hi) ⟶ T)
    (f : NativeActualCechEndSlot (nativeD5PublishedCompletedOrderedAtlas K c i hi) T
      nativeD5PublishedCompletedV2ColumnSlot) :
    let A := nativeD5PublishedCompletedOrderedAtlas K c i hi
    let P := nativeD5PublishedCompletedCechFaces K c i hi T hT
    let h := nativeD5PublishedCompletedV2ColumnSlot_subset
    let hs := nativeD5PublishedCompletedV2ColumnSlot_nonempty
    nativeActualLocalFreeColumnRead j (nativeAtlasFiniteIntersection A nativeD5PublishedCompletedV2USixthColumnSlot)
        ((P.face hs h).map f) =
      nativeActualSectionsRestriction
        (nativeAtlasFiniteIntersection A nativeD5PublishedCompletedV2ColumnSlot)
        (nativeAtlasFiniteIntersection A nativeD5PublishedCompletedV2USixthColumnSlot)
        (nativeAtlasFiniteIntersection_subset A h) T
        (nativeActualLocalFreeColumnRead j (nativeAtlasFiniteIntersection A nativeD5PublishedCompletedV2ColumnSlot) f) :=
  nativeActualLocalFreeColumnRead_face j _ _ _
    ((nativeD5PublishedCompletedCechFaces K c i hi T hT).face
      nativeD5PublishedCompletedV2ColumnSlot_nonempty nativeD5PublishedCompletedV2ColumnSlot_subset) f

#print axioms nativeD5PublishedCompletedV2USixth_freeColumnRead
end HigherReconstruction.D5ActualAffine
end
