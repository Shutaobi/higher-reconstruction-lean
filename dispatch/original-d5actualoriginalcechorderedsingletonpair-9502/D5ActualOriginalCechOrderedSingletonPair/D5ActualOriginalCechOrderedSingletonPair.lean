import D5ActualOriginalCechAnchorHZero
import HigherReconstruction.D5GeoCechRestrictions

/-! The actual ordered pair of original singleton indices. The
smaller label is erased with +1 and the larger with -1 under
the literal signed convention used by the original differential. -/
namespace HigherReconstruction.D5ActualAffine
open HigherReconstruction.D5Contact.Formal.Geometry.Cech

theorem nativeD5OriginalCechOrderedSingletonPair_notMem (a b : Fin 6) (hab : a < b) :
    a ∉ (nativeD5OriginalCechAnchorSingletonIndex b).val := by
  change a ∉ insert b (∅ : Finset (Fin 6))
  simp [ne_of_lt hab]

def nativeD5OriginalCechOrderedSingletonPair (a b : Fin 6) (hab : a < b) : Intersection 6 1 :=
  nativeD5OriginalCechAnchorInsertIndex a (nativeD5OriginalCechAnchorSingletonIndex b)
    (nativeD5OriginalCechOrderedSingletonPair_notMem a b hab)

theorem nativeD5OriginalCechOrderedSingletonPair_signs (a b : Fin 6) (hab : a < b) :
    let s := nativeD5OriginalCechOrderedSingletonPair a b hab
    sign s.val a = 1 ∧ sign s.val b = -1 := by
  change sign (insert a (insert b (∅ : Finset (Fin 6)))) a = 1 ∧
    sign (insert a (insert b (∅ : Finset (Fin 6)))) b = -1
  have hba : ¬ b < a := not_lt.mpr (le_of_lt hab)
  simp [sign, Finset.filter_insert, Finset.filter_singleton, hab, hba]

#print axioms nativeD5OriginalCechOrderedSingletonPair_notMem
#print axioms nativeD5OriginalCechOrderedSingletonPair
#print axioms nativeD5OriginalCechOrderedSingletonPair_signs
end HigherReconstruction.D5ActualAffine
