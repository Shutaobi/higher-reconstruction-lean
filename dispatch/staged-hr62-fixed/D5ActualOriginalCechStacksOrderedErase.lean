import D5ActualOriginalCechStacksOrderedIndex

/-! Erasing a native face deletes exactly the corresponding position
of the strictly increasing tuple, not a differently numbered chart. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Cech

theorem nativeCechStacksOrderedIndex_face {m n : ℕ} (s : Intersection m (n + 1))
    (k : Fin ((n + 1) + 1)) :
    nativeCechStacksOrderedIndex m n (face s (nativeCechStacksFace s k)) =
      (Fin.succAboveOrderEmb k).trans (nativeCechStacksOrderedIndex m (n + 1) s) := by
  symm
  apply Finset.orderEmbOfFin_unique'
  intro j
  change (s.val.orderEmbOfFin s.property) (k.succAbove j) ∈
    s.val.erase (s.val.orderEmbOfFin s.property k)
  refine Finset.mem_erase.mpr ⟨?_, Finset.orderEmbOfFin_mem _ _ _⟩
  exact fun he => Fin.succAbove_ne k j ((s.val.orderEmbOfFin s.property).injective he)

#print axioms nativeCechStacksOrderedIndex_face
end HigherReconstruction.D5Contact.Formal.Geometry.Cech
end
