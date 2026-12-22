import HigherReconstruction.HR67SameFFiniteCechTupleORows
import HigherReconstruction.HR67SameFFiniteCechAlternatingTuple
import Mathlib.Algebra.BigOperators.Fin

/-! Repeated triples with an adjacent repeated entry. The face retaining
that repetition has zero alternating value; the two other literal face
tuples agree and are restricted by the same original O map. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open scoped BigOperators
universe u
variable {X : Scheme.{u}} [CompactSpace X] {R : CommRingCat.{u}}

private theorem nativeSameFFiniteCechAdjacent_finTwo (i : Fin 2) : i = 0 ∨ i = 1 := by
  have hi : i.val < 2 := i.isLt
  have h : i.val = 0 ∨ i.val = 1 := by omega
  exact h.elim (fun h₀ => Or.inl (Fin.ext h₀)) (fun h₁ => Or.inr (Fin.ext h₁))

theorem nativeSameFFiniteCechTupleODeltaOne_repeatLeft (f : X ⟶ Spec R)
    (x : Slots (NativeSameFFiniteCechOSections X) 1)
    (v : Fin 3 → Fin (nativeSameFFiniteAffineSize X)) (h : v 0 = v 1) :
    nativeSameFFiniteCechTupleODelta f (fun w => nativeSameFFiniteCechAlternatingTuple x w) v = 0 := by
  let y : NativeSameFFiniteCechOTupleSlots X 1 := fun w => nativeSameFFiniteCechAlternatingTuple x w
  let b : Fin 3 → NativeSameFFiniteCechOSections X (Finset.univ.image v) :=
    nativeSameFFiniteCechTupleOFaceValue f y v
  have hf : nativeSameFFiniteCechTupleOFace v 0 = nativeSameFFiniteCechTupleOFace v 1 := by
    funext j
    rcases nativeSameFFiniteCechAdjacent_finTwo j with rfl | rfl
    · exact h.symm
    · rfl
  have hs : b 0 = b 1 := nativeSameFFiniteCechTupleOFaceValue_congr f y v hf
  have hv : ¬ Function.Injective (nativeSameFFiniteCechTupleOFace v 2) := by
    intro g
    apply (by decide : (0 : Fin 2) ≠ 1)
    apply g
    exact h
  have hz : b 2 = 0 := nativeSameFFiniteCechTupleOFaceValue_zero f y v 2
    (nativeSameFFiniteCechAlternatingTuple_of_repeat x _ hv)
  change (∑ j : Fin 3, (-1 : ℤ) ^ (j : ℕ) • b j) = 0
  rw [Fin.sum_univ_three]
  change (1 : ℤ) • b 0 + (-1 : ℤ) • b 1 + (1 : ℤ) • b 2 = 0
  simp only [hs, hz, one_smul, neg_smul, add_neg_cancel, add_zero]

theorem nativeSameFFiniteCechTupleODeltaOne_repeatRight (f : X ⟶ Spec R)
    (x : Slots (NativeSameFFiniteCechOSections X) 1)
    (v : Fin 3 → Fin (nativeSameFFiniteAffineSize X)) (h : v 1 = v 2) :
    nativeSameFFiniteCechTupleODelta f (fun w => nativeSameFFiniteCechAlternatingTuple x w) v = 0 := by
  let y : NativeSameFFiniteCechOTupleSlots X 1 := fun w => nativeSameFFiniteCechAlternatingTuple x w
  let b : Fin 3 → NativeSameFFiniteCechOSections X (Finset.univ.image v) :=
    nativeSameFFiniteCechTupleOFaceValue f y v
  have hf : nativeSameFFiniteCechTupleOFace v 1 = nativeSameFFiniteCechTupleOFace v 2 := by
    funext j
    rcases nativeSameFFiniteCechAdjacent_finTwo j with rfl | rfl
    · rfl
    · exact h.symm
  have hs : b 1 = b 2 := nativeSameFFiniteCechTupleOFaceValue_congr f y v hf
  have hv : ¬ Function.Injective (nativeSameFFiniteCechTupleOFace v 0) := by
    intro g
    apply (by decide : (0 : Fin 2) ≠ 1)
    apply g
    exact h
  have hz : b 0 = 0 := nativeSameFFiniteCechTupleOFaceValue_zero f y v 0
    (nativeSameFFiniteCechAlternatingTuple_of_repeat x _ hv)
  change (∑ j : Fin 3, (-1 : ℤ) ^ (j : ℕ) • b j) = 0
  rw [Fin.sum_univ_three]
  change (1 : ℤ) • b 0 + (-1 : ℤ) • b 1 + (1 : ℤ) • b 2 = 0
  simp only [hs, hz, one_smul, neg_smul, zero_add, neg_add_cancel]

#print axioms nativeSameFFiniteCechTupleODeltaOne_repeatLeft
#print axioms nativeSameFFiniteCechTupleODeltaOne_repeatRight
end HigherReconstruction.D5ActualAffine
end
