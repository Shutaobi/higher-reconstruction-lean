import D5ActualOriginalOldSameUOrderedSixFaceSpec
import D5ActualOriginalCechStacksOrderedErase
import D5ActualOriginalCechStacksTupleAffine

/-! The RΓ comparison for U itself over the old scheme uses the
same six opens. Arbitrary tuples, including repetitions, have
their true old Spec presentation. The strictly increasing
specialization reads each same old signed support. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMIndependentOldRawAtlas
universe u

variable (K : Type u) [Field K] [CharZero K]

def nativeD5OriginalOldSameUStacksTupleWindow {n : ℕ} (t : Fin (n + 1) → Fin 6) :
    (independentOldRawScheme K).Opens :=
  Finset.univ.inf ((nativeD5OriginalOldSameUOrderedSixCover K) ∘ t)

theorem nativeD5OriginalOldSameUStacksTupleWindow_support {n : ℕ} (t : Fin (n + 1) → Fin 6) :
    nativeD5OriginalOldSameUStacksTupleWindow K t =
      nativeAtlasFiniteIntersection (nativeD5OriginalOldSameUOrderedSixCover K) (Finset.univ.image t) :=
  (Finset.inf_image Finset.univ t (nativeD5OriginalOldSameUOrderedSixCover K)).symm

def nativeD5OriginalOldSameUStacksTupleSpecPresentation {n : ℕ} (t : Fin (n + 1) → Fin 6) :
    NativeActualSpecOpenPresentation (nativeD5OriginalOldSameUStacksTupleWindow K t) := by
  rw [nativeD5OriginalOldSameUStacksTupleWindow_support]
  exact nativeD5OriginalOldSameUOrderedSixFaceSpec K _
    (nativeD5OriginalCechTupleSupport_nonempty t)

theorem nativeD5OriginalOldSameUStacksTupleWindow_ordered {n : ℕ} (s : Intersection 6 n) :
    nativeD5OriginalOldSameUStacksTupleWindow K (nativeCechStacksOrderedIndex 6 n s) =
      nativeAtlasFiniteIntersection (nativeD5OriginalOldSameUOrderedSixCover K) s.val := by
  rw [nativeD5OriginalOldSameUStacksTupleWindow_support]
  have e : Finset.univ.image (nativeCechStacksOrderedIndex 6 n s) = s.val :=
    Finset.image_orderEmbOfFin_univ s.val s.property
  rw [e]

def nativeD5OriginalOldSameUStacksTupleDrop {n : ℕ} (t : StacksIncreasingIndex 6 (n + 1))
    (j : Fin ((n + 1) + 1)) :
    nativeD5OriginalOldSameUStacksTupleWindow K t ⟶
      nativeD5OriginalOldSameUStacksTupleWindow K ((Fin.succAboveOrderEmb j).trans t) :=
  homOfLE (by
    unfold nativeD5OriginalOldSameUStacksTupleWindow
    apply Finset.le_inf
    intro k _
    exact Finset.inf_le (Finset.mem_univ (j.succAbove k)))

theorem nativeD5OriginalOldSameUStacksTupleWindow_orderedFace {n : ℕ}
    (s : Intersection 6 (n + 1)) (j : Fin ((n + 1) + 1)) :
    nativeD5OriginalOldSameUStacksTupleWindow K
        ((Fin.succAboveOrderEmb j).trans (nativeCechStacksOrderedIndex 6 (n + 1) s)) =
      nativeAtlasFiniteIntersection (nativeD5OriginalOldSameUOrderedSixCover K)
        (face s (nativeCechStacksFace s j)).val := by
  rw [← nativeCechStacksOrderedIndex_face s j]
  exact nativeD5OriginalOldSameUStacksTupleWindow_ordered K (face s (nativeCechStacksFace s j))

#print axioms nativeD5OriginalOldSameUStacksTupleWindow_support
#print axioms nativeD5OriginalOldSameUStacksTupleSpecPresentation
#print axioms nativeD5OriginalOldSameUStacksTupleWindow_ordered
#print axioms nativeD5OriginalOldSameUStacksTupleDrop
#print axioms nativeD5OriginalOldSameUStacksTupleWindow_orderedFace
end HigherReconstruction.D5ActualAffine
end
