import D5ActualOriginalCechCoefficientStacksOrderedCore

/-! Deleting a position gives the original restriction of the
actual coefficient sheaf on the same tuple intersections. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue
universe u
variable (K : Type u) [Field K] [CharZero K]
variable (E : (literalSixChartScheme K).Modules)

theorem nativeD5OriginalCechCoefficientOrderedAddEquiv_read_at (n : ℕ)
    (c : NativeD5OriginalCechSectionSlots K E ⊤ n)
    (s : Intersection 6 n) (t : StacksIncreasingIndex 6 n)
    (h : nativeCechStacksOrderedIndex 6 n s = t)
    (hW : nativeD5OriginalCechWindow K ⊤ s.val = nativeD5OriginalCechTupleOpen K t) :
    nativeD5OriginalCechCoefficientOrderedAddEquiv K E n c t =
      nativeActualCechOpenSectionAddCast E hW (c s) := by
  subst t
  exact nativeD5OriginalCechCoefficientOrderedAddEquiv_read K E n c s

theorem nativeD5OriginalCechCoefficientOrdered_addCast_restriction (n : ℕ)
    (c : NativeD5OriginalCechSectionSlots K E ⊤ n)
    (s : Intersection 6 (n + 1)) (j : Fin ((n + 1) + 1)) :
    nativeActualCechOpenSectionAddCast E (nativeD5OriginalCechTupleOpen_orderedWindow K s).symm
      (E.val.map (nativeD5OriginalCechWindow_restriction K ⊤
        (Finset.erase_subset (nativeCechStacksFace s j).val s.val)).op
        (c (face s (nativeCechStacksFace s j)))) =
      E.val.map (nativeD5OriginalCechTupleDrop K (nativeCechStacksOrderedIndex 6 (n + 1) s) j).op
        (nativeD5OriginalCechCoefficientOrderedAddEquiv K E n c
          ((Fin.succAboveOrderEmb j).trans (nativeCechStacksOrderedIndex 6 (n + 1) s))) := by
  rw [nativeD5OriginalCechCoefficientOrderedAddEquiv_read_at K E n c
    (face s (nativeCechStacksFace s j)) _ (nativeCechStacksOrderedIndex_face s j)
    (nativeD5OriginalCechTupleOpen_orderedFace K s j).symm]
  exact nativeActualCechOpenSectionAddCast_restrict E
    (nativeD5OriginalCechTupleOpen_orderedFace K s j).symm
    (nativeD5OriginalCechTupleOpen_orderedWindow K s).symm _ _ _

#print axioms nativeD5OriginalCechCoefficientOrderedAddEquiv_read_at
#print axioms nativeD5OriginalCechCoefficientOrdered_addCast_restriction
end HigherReconstruction.D5ActualAffine
end
