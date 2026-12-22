import D5ActualOriginalCechAnchorHZero
import HigherReconstruction.D5ActualCechAnchorCrossSign

/-! The separate degree-zero support read for the off-anchor deletion.
This only identifies the actual indexed source; it does not identify
the empty-window augmentation or prove an exactness statement. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open HigherReconstruction.D5Contact.Formal.Geometry.Cech

theorem nativeD5OriginalCechDegreeZero_erase_empty (s : Intersection 6 0) (b : Face s.val) :
    s.val.erase b.val = ∅ := by
  apply Finset.card_eq_zero.mp
  exact (Finset.card_erase_of_mem b.property).trans (by rw [s.property])

theorem nativeD5OriginalCechDegreeZeroAbsent_otherFaceIndex
    (s : Intersection 6 0) (a : Fin 6) (ha : a ∉ s.val) (b : Face s.val) :
    face (nativeD5OriginalCechAnchorInsertIndex a s ha)
        (⟨b.val, Finset.mem_insert.mpr (Or.inr b.property)⟩ :
          Face (nativeD5OriginalCechAnchorInsertIndex a s ha).val) =
      nativeD5OriginalCechAnchorSingletonIndex a := by
  apply Subtype.ext
  change (insert a s.val).erase b.val = insert a (∅ : Finset (Fin 6))
  rw [nativeActualCechAnchor_erase_other s.val a b.val ha b.property,
    nativeD5OriginalCechDegreeZero_erase_empty s b]

#print axioms nativeD5OriginalCechDegreeZero_erase_empty
#print axioms nativeD5OriginalCechDegreeZeroAbsent_otherFaceIndex
end HigherReconstruction.D5ActualAffine
end
