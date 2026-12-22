import D5ActualOriginalEndCechStacksTupleAddEquiv

/-! A deleted tuple position reads the same Čech cochain component
and the same within-original-window restriction. Both presheaf
slots are sections of the original E = End(T). -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue
universe u
variable (K : Type u) [Field K] [CharZero K]
variable (T : (literalSixChartScheme K).Modules)

theorem nativeD5OriginalEndCechOrderedAddEquiv_read_at (n : ℕ)
    (c : NativeD5OriginalCechSectionSlots K (nativeActualMeetEndModuleSheaf T) ⊤ n)
    (s : Intersection 6 n) (t : StacksIncreasingIndex 6 n)
    (h : nativeCechStacksOrderedIndex 6 n s = t)
    (hW : nativeD5OriginalCechWindow K ⊤ s.val = nativeD5OriginalCechTupleOpen K t) :
    nativeD5OriginalEndCechOrderedAddEquiv K T n c t =
      nativeActualCechOpenSectionAddCast (nativeActualMeetEndModuleSheaf T) hW (c s) := by
  subst t
  exact nativeD5OriginalEndCechOrderedAddEquiv_read K T n c s

theorem nativeD5OriginalEndCechOrdered_addCast_restriction (n : ℕ)
    (c : NativeD5OriginalCechSectionSlots K (nativeActualMeetEndModuleSheaf T) ⊤ n)
    (s : Intersection 6 (n + 1)) (j : Fin ((n + 1) + 1)) :
    let E := nativeActualMeetEndModuleSheaf T
    nativeActualCechOpenSectionAddCast E (nativeD5OriginalCechTupleOpen_orderedWindow K s).symm
      (E.val.map (nativeD5OriginalCechWindow_restriction K ⊤
        (Finset.erase_subset (nativeCechStacksFace s j).val s.val)).op
        (c (face s (nativeCechStacksFace s j)))) =
      E.val.map (nativeD5OriginalCechTupleDrop K (nativeCechStacksOrderedIndex 6 (n + 1) s) j).op
        (nativeD5OriginalEndCechOrderedAddEquiv K T n c
          ((Fin.succAboveOrderEmb j).trans (nativeCechStacksOrderedIndex 6 (n + 1) s))) := by
  dsimp only
  rw [nativeD5OriginalEndCechOrderedAddEquiv_read_at K T n c (face s (nativeCechStacksFace s j)) _
    (nativeCechStacksOrderedIndex_face s j) (nativeD5OriginalCechTupleOpen_orderedFace K s j).symm]
  exact nativeActualCechOpenSectionAddCast_restrict (nativeActualMeetEndModuleSheaf T)
    (nativeD5OriginalCechTupleOpen_orderedFace K s j).symm
    (nativeD5OriginalCechTupleOpen_orderedWindow K s).symm _ _ _

#print axioms nativeD5OriginalEndCechOrdered_addCast_restriction
end HigherReconstruction.D5ActualAffine
end
