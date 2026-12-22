import HigherReconstruction.D5GeoCechRestrictions
import Mathlib.Data.Finset.Sort

/-! Strictly increasing tuples in Stacks 20.23.2 and the literal
cardinality-indexed supports of the native Čech complex. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Cech

abbrev StacksIncreasingIndex (m n : ℕ) := Fin (n + 1) ↪o Fin m

def nativeCechStacksOrderedSupport {m n : ℕ} (t : StacksIncreasingIndex m n) : Intersection m n :=
  ⟨Finset.univ.map t.toEmbedding, by
    simp only [Finset.card_map, Finset.card_univ, Fintype.card_fin]⟩

def nativeCechStacksOrderedIndex (m n : ℕ) : Intersection m n ≃ StacksIncreasingIndex m n where
  toFun s := s.val.orderEmbOfFin s.property
  invFun := nativeCechStacksOrderedSupport
  left_inv s := Subtype.ext (Finset.map_orderEmbOfFin_univ s.val s.property)
  right_inv t := by
    have h (k : Fin (n + 1)) : t k ∈ (nativeCechStacksOrderedSupport t).val :=
      Finset.mem_map.mpr ⟨k, Finset.mem_univ _, rfl⟩
    exact (Finset.orderEmbOfFin_unique' (nativeCechStacksOrderedSupport t).property h).symm

def nativeCechStacksFace {m n : ℕ} (s : Intersection m n) : Fin (n + 1) ≃o Face s.val :=
  s.val.orderIsoOfFin s.property

theorem nativeCechStacksFace_val {m n : ℕ} (s : Intersection m n) (k : Fin (n + 1)) :
    (nativeCechStacksFace s k).val = nativeCechStacksOrderedIndex m n s k := rfl

#print axioms nativeCechStacksOrderedSupport
#print axioms nativeCechStacksOrderedIndex
#print axioms nativeCechStacksFace_val
end HigherReconstruction.D5Contact.Formal.Geometry.Cech
end
