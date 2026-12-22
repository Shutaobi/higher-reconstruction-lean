import D5ActualOriginalOldSameUStacksTupleWindow
import D5ActualOriginalOldSameUOrderedTopSlotsAddEquiv
import D5ActualOriginalCechStacksSectionOpenCast
import D5ActualCechDependentIndexedAddEquiv

/-! Actual old U sections under the ordered support-to-tuple
equivalence. The same old restriction is read at every deleted
position, before any comparison with sheaf cohomology. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMIndependentOldRawAtlas
universe u

variable (K : Type u) [Field K] [CharZero K] (U : (independentOldRawScheme K).Modules)

abbrev NativeD5OriginalOldSameUStacksTupleSlots (n : ℕ) : Type u :=
  ∀ t : StacksIncreasingIndex 6 n, chartSections (nativeD5OriginalOldSameUStacksTupleWindow K t) U

def nativeD5OriginalOldSameUStacksTuplePoint (n : ℕ) (s : Intersection 6 n) :
    chartSections (nativeAtlasFiniteIntersection (nativeD5OriginalOldSameUOrderedSixCover K) s.val) U ≃+
      chartSections (nativeD5OriginalOldSameUStacksTupleWindow K (nativeCechStacksOrderedIndex 6 n s)) U :=
  nativeActualCechOpenSectionAddCast U (nativeD5OriginalOldSameUStacksTupleWindow_ordered K s).symm

def nativeD5OriginalOldSameUStacksTupleAddEquiv (n : ℕ) :
    NativeD5OriginalOldSameUOrderedSlots K U n ≃+
      NativeD5OriginalOldSameUStacksTupleSlots K U n :=
  nativeActualCechIndexedAddEquiv (nativeCechStacksOrderedIndex 6 n)
    (nativeD5OriginalOldSameUStacksTuplePoint K U n)

theorem nativeD5OriginalOldSameUStacksTupleAddEquiv_read (n : ℕ)
    (c : NativeD5OriginalOldSameUOrderedSlots K U n)
    (s : Intersection 6 n) (t : StacksIncreasingIndex 6 n)
    (h : nativeCechStacksOrderedIndex 6 n s = t)
    (hW : nativeAtlasFiniteIntersection (nativeD5OriginalOldSameUOrderedSixCover K) s.val =
      nativeD5OriginalOldSameUStacksTupleWindow K t) :
    nativeD5OriginalOldSameUStacksTupleAddEquiv K U n c t =
      nativeActualCechOpenSectionAddCast U hW (c s) := by
  subst t
  rw [nativeD5OriginalOldSameUStacksTupleAddEquiv, nativeActualCechIndexedAddEquiv_read]
  rfl

theorem nativeD5OriginalOldSameUStacksTuple_addCast_restriction (n : ℕ)
    (c : NativeD5OriginalOldSameUOrderedSlots K U n)
    (s : Intersection 6 (n + 1)) (j : Fin ((n + 1) + 1)) :
    nativeActualCechOpenSectionAddCast U
      (nativeD5OriginalOldSameUStacksTupleWindow_ordered K s).symm
      (U.val.map (homOfLE (nativeAtlasFiniteIntersection_subset
        (nativeD5OriginalOldSameUOrderedSixCover K)
        (Finset.erase_subset (nativeCechStacksFace s j).val s.val))).op
        (c (face s (nativeCechStacksFace s j)))) =
      U.val.map (nativeD5OriginalOldSameUStacksTupleDrop K (nativeCechStacksOrderedIndex 6 (n + 1) s) j).op
        (nativeD5OriginalOldSameUStacksTupleAddEquiv K U n c
          ((Fin.succAboveOrderEmb j).trans (nativeCechStacksOrderedIndex 6 (n + 1) s))) := by
  rw [nativeD5OriginalOldSameUStacksTupleAddEquiv_read K U n c
    (face s (nativeCechStacksFace s j)) _ (nativeCechStacksOrderedIndex_face s j)
    (nativeD5OriginalOldSameUStacksTupleWindow_orderedFace K s j).symm]
  exact nativeActualCechOpenSectionAddCast_restrict U
    (nativeD5OriginalOldSameUStacksTupleWindow_orderedFace K s j).symm
    (nativeD5OriginalOldSameUStacksTupleWindow_ordered K s).symm _ _ _

#print axioms nativeD5OriginalOldSameUStacksTupleAddEquiv
#print axioms nativeD5OriginalOldSameUStacksTupleAddEquiv_read
#print axioms nativeD5OriginalOldSameUStacksTuple_addCast_restriction
end HigherReconstruction.D5ActualAffine
end
