import D5ActualOriginalCechStacksOrderedErase
import D5ActualOriginalCechStacksTupleAffine
import D5ActualOriginalCechWindowAnchor

/-! The tuple intersection and the exact original Čech window are
the same open. Deleting a tuple position gives its actual open
restriction, by uniqueness of arrows between those same opens. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue
universe u
variable (K : Type u) [Field K] [CharZero K]

theorem nativeD5OriginalCechTupleOpen_orderedWindow {n : ℕ} (s : Intersection 6 n) :
    nativeD5OriginalCechTupleOpen K (nativeCechStacksOrderedIndex 6 n s) =
      nativeD5OriginalCechWindow K ⊤ s.val := by
  rw [nativeD5OriginalCechTupleOpen_support]
  have e : Finset.univ.image (nativeCechStacksOrderedIndex 6 n s) = s.val :=
    Finset.image_orderEmbOfFin_univ s.val s.property
  rw [e]
  exact (inf_eq_right.mpr le_top).symm

def nativeD5OriginalCechTupleDrop {n : ℕ} (t : StacksIncreasingIndex 6 (n + 1))
    (j : Fin ((n + 1) + 1)) :
    nativeD5OriginalCechTupleOpen K t ⟶
      nativeD5OriginalCechTupleOpen K ((Fin.succAboveOrderEmb j).trans t) :=
  homOfLE (by
    unfold nativeD5OriginalCechTupleOpen
    apply Finset.le_inf
    intro k _
    exact Finset.inf_le (Finset.mem_univ (j.succAbove k)))

theorem nativeD5OriginalCechTupleOpen_orderedFace {n : ℕ} (s : Intersection 6 (n + 1))
    (j : Fin ((n + 1) + 1)) :
    nativeD5OriginalCechTupleOpen K
        ((Fin.succAboveOrderEmb j).trans (nativeCechStacksOrderedIndex 6 (n + 1) s)) =
      nativeD5OriginalCechWindow K ⊤ (face s (nativeCechStacksFace s j)).val := by
  rw [← nativeCechStacksOrderedIndex_face s j]
  exact nativeD5OriginalCechTupleOpen_orderedWindow K (face s (nativeCechStacksFace s j))

theorem nativeD5OriginalCechTupleDrop_actual_restriction {n : ℕ} (s : Intersection 6 (n + 1))
    (j : Fin ((n + 1) + 1)) :
    eqToHom (nativeD5OriginalCechTupleOpen_orderedWindow K s).symm ≫
      nativeD5OriginalCechTupleDrop K (nativeCechStacksOrderedIndex 6 (n + 1) s) j ≫
        eqToHom (nativeD5OriginalCechTupleOpen_orderedFace K s j) =
      nativeD5OriginalCechWindow_restriction K ⊤
        (Finset.erase_subset (nativeCechStacksFace s j).val s.val) :=
  Subsingleton.elim _ _

#print axioms nativeD5OriginalCechTupleOpen_orderedWindow
#print axioms nativeD5OriginalCechTupleOpen_orderedFace
#print axioms nativeD5OriginalCechTupleDrop_actual_restriction
end HigherReconstruction.D5ActualAffine
end
