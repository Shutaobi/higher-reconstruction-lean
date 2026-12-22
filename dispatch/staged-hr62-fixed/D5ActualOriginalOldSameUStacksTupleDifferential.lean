import D5ActualOriginalOldSameUStacksTupleSections
import D5ActualOriginalOldSameUOrderedTopSlotsDifferential
import D5ActualOriginalCechStacksOrderedSign

/-! Position signs commute with the exact old-U support-to-tuple
section equivalence, on the same old six-cover. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMIndependentOldRawAtlas
open scoped BigOperators
universe u

variable (K : Type u) [Field K] [CharZero K] (U : (independentOldRawScheme K).Modules)

def nativeD5OriginalOldSameUStacksTupleDifferential (n : ℕ)
    (x : NativeD5OriginalOldSameUStacksTupleSlots K U n) :
    NativeD5OriginalOldSameUStacksTupleSlots K U (n + 1) :=
  fun t => ∑ j : Fin ((n + 1) + 1), (((-1 : ℤ) ^ (j : ℕ)) •
    U.val.map (nativeD5OriginalOldSameUStacksTupleDrop K t j).op
      (x ((Fin.succAboveOrderEmb j).trans t)) :
      chartSections (nativeD5OriginalOldSameUStacksTupleWindow K t) U)

theorem nativeD5OriginalOldSameUStacksTupleDifferential_compare (n : ℕ)
    (c : NativeD5OriginalOldSameUOrderedSlots K U n) :
    nativeD5OriginalOldSameUStacksTupleAddEquiv K U (n + 1)
      (nativeD5OriginalOldSameUOrderedDifferential K U n c) =
        nativeD5OriginalOldSameUStacksTupleDifferential K U n
          (nativeD5OriginalOldSameUStacksTupleAddEquiv K U n c) := by
  funext t
  obtain ⟨s, rfl⟩ := (nativeCechStacksOrderedIndex 6 (n + 1)).surjective t
  rw [nativeD5OriginalOldSameUStacksTupleAddEquiv_read K U (n + 1) _
    s _ rfl (nativeD5OriginalOldSameUStacksTupleWindow_ordered K s).symm]
  let W := nativeAtlasFiniteIntersection (nativeD5OriginalOldSameUOrderedSixCover K) s.val
  let f (i : Face s.val) : chartSections W U :=
    sign s.val i.val • U.val.map (homOfLE (nativeAtlasFiniteIntersection_subset
      (nativeD5OriginalOldSameUOrderedSixCover K) (Finset.erase_subset i.val s.val))).op
      (c (face s i))
  have positions : nativeD5OriginalOldSameUOrderedDifferential K U n c s =
      ∑ j : Fin ((n + 1) + 1), (((-1 : ℤ) ^ (j : ℕ)) •
        U.val.map (homOfLE (nativeAtlasFiniteIntersection_subset
          (nativeD5OriginalOldSameUOrderedSixCover K)
          (Finset.erase_subset (nativeCechStacksFace s j).val s.val))).op
          (c (face s (nativeCechStacksFace s j))) : chartSections W U) := by
    calc
      _ = ∑ i : Face s.val, f i := rfl
      _ = ∑ j : Fin ((n + 1) + 1), f (nativeCechStacksFace s j) :=
        (Equiv.sum_comp (nativeCechStacksFace s).toEquiv f).symm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro j _
        dsimp only [f]
        rw [nativeCechStacksOrderedIndex_sign s j]
  rw [positions, map_sum]
  unfold nativeD5OriginalOldSameUStacksTupleDifferential
  apply Finset.sum_congr rfl
  intro j _
  rw [map_zsmul]
  exact congrArg
    (fun x : chartSections (nativeD5OriginalOldSameUStacksTupleWindow K
      (nativeCechStacksOrderedIndex 6 (n + 1) s)) U => ((-1 : ℤ) ^ (j : ℕ)) • x)
    (nativeD5OriginalOldSameUStacksTuple_addCast_restriction K U n c s j)

#print axioms nativeD5OriginalOldSameUStacksTupleDifferential
#print axioms nativeD5OriginalOldSameUStacksTupleDifferential_compare
end HigherReconstruction.D5ActualAffine
end
