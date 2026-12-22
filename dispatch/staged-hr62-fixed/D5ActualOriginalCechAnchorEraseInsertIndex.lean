import D5ActualOriginalCechAnchorHPositive
import HigherReconstruction.D5ActualCechAnchorCrossSign

/-! The literal face indices of the inserted support in arbitrary
degree, for the actual ordered original six-chart Čech product.
The off-anchor index and its previously established support
identity identify the same slot, not just two windows of equal size. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open HigherReconstruction.D5Contact.Formal.Geometry.Cech

def nativeD5OriginalCechInsertedAnchorFace {n : ℕ}
    (a : Fin 6) (s : Intersection 6 n) (ha : a ∉ s.val) :
    Face (nativeD5OriginalCechAnchorInsertIndex a s ha).val :=
  ⟨a, Finset.mem_insert_self _ _⟩

def nativeD5OriginalCechInsertedOtherFace {n : ℕ}
    (a : Fin 6) (s : Intersection 6 n) (ha : a ∉ s.val) (b : Face s.val) :
    Face (nativeD5OriginalCechAnchorInsertIndex a s ha).val :=
  ⟨b.val, Finset.mem_insert.mpr (Or.inr b.property)⟩

theorem nativeD5OriginalCechInsertedAnchorFace_index {n : ℕ}
    (a : Fin 6) (s : Intersection 6 n) (ha : a ∉ s.val) :
    face (nativeD5OriginalCechAnchorInsertIndex a s ha)
      (nativeD5OriginalCechInsertedAnchorFace a s ha) = s := by
  apply Subtype.ext
  change (insert a s.val).erase a = s.val
  ext j
  by_cases hj : j = a
  · subst j
    simp [ha]
  · simp [Finset.mem_erase, hj]

theorem nativeD5OriginalCechAnchor_absent_face {n : ℕ}
    (a : Fin 6) (s : Intersection 6 (n + 1)) (ha : a ∉ s.val) (b : Face s.val) :
    a ∉ (face s b).val :=
  fun hb => ha (Finset.erase_subset b.val s.val hb)

theorem nativeD5OriginalCechInsertedOtherFace_index {n : ℕ}
    (a : Fin 6) (s : Intersection 6 (n + 1)) (ha : a ∉ s.val) (b : Face s.val) :
    face (nativeD5OriginalCechAnchorInsertIndex a s ha)
        (nativeD5OriginalCechInsertedOtherFace a s ha b) =
      nativeD5OriginalCechAnchorInsertIndex a (face s b)
        (nativeD5OriginalCechAnchor_absent_face a s ha b) := by
  apply Subtype.ext
  change (insert a s.val).erase b.val = insert a (s.val.erase b.val)
  exact nativeActualCechAnchor_erase_other s.val a b.val ha b.property

#print axioms nativeD5OriginalCechInsertedAnchorFace_index
#print axioms nativeD5OriginalCechAnchor_absent_face
#print axioms nativeD5OriginalCechInsertedOtherFace_index
end HigherReconstruction.D5ActualAffine
end
