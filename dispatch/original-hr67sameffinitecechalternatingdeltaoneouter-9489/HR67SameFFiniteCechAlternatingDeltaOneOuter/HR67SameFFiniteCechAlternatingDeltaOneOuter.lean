import HigherReconstruction.HR67SameFFiniteCechAlternatingTupleRestrictionPermute
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-! When a triple repeats only the outside entry, its middle face has
zero alternating value and its two remaining face tuples are reversals.
Their signs cancel after restriction to the very same O-section module. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open scoped BigOperators
universe u
variable {X : Scheme.{u}} [CompactSpace X] {R : CommRingCat.{u}}

theorem nativeSameFFiniteCechTupleODeltaOne_repeatOuter (f : X ⟶ Spec R)
    (x : Slots (NativeSameFFiniteCechOSections X) 1)
    (v : Fin 3 → Fin (nativeSameFFiniteAffineSize X))
    (h : v 0 = v 2) (hne : v 0 ≠ v 1) :
    nativeSameFFiniteCechTupleODelta f (fun w => nativeSameFFiniteCechAlternatingTuple x w) v = 0 := by
  let y : NativeSameFFiniteCechOTupleSlots X 1 := fun w => nativeSameFFiniteCechAlternatingTuple x w
  let b : Fin 3 → NativeSameFFiniteCechOSections X (Finset.univ.image v) :=
    nativeSameFFiniteCechTupleOFaceValue f y v
  let w := nativeSameFFiniteCechTupleOFace v (2 : Fin 3)
  let p : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  have hp₀ : p 0 = 1 := Equiv.swap_apply_left _ _
  have hp₁ : p 1 = 0 := Equiv.swap_apply_right _ _
  have hf : nativeSameFFiniteCechTupleOFace v 0 = (fun i => w (p i)) := by
    funext i
    fin_cases i
    · change w 1 = w (p 0)
      exact (congrArg w hp₀).symm
    · change v 2 = w (p 1)
      exact h.symm.trans (congrArg w hp₁).symm
  have hw : Function.Injective w := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact (hne hij).elim
    · exact (hne hij.symm).elim
    · rfl
  have ha : Finset.univ.image (fun i => w (p i)) ⊆ Finset.univ.image v := by
    rw [← hf]
    exact nativeSameFFiniteCechTupleOFace_subset v 0
  have hp : b 0 = (Equiv.Perm.sign p : ℤ) • b 2 :=
    (nativeSameFFiniteCechTupleORead_congr f y v (nativeSameFFiniteCechTupleOFace_subset v 0)
      ha hf).trans
      (nativeSameFFiniteCechAlternatingTuple_read_permute f x v w p hw ha
        (nativeSameFFiniteCechTupleOFace_subset v 2))
  have hs : Equiv.Perm.sign p = -1 := Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1)
  have hb : b 0 = -b 2 := by
    rw [hs] at hp
    change b 0 = (-1 : ℤ) • b 2 at hp
    simpa only [neg_smul, one_smul] using hp
  have hv : ¬ Function.Injective (nativeSameFFiniteCechTupleOFace v 1) := by
    intro g
    apply (by decide : (0 : Fin 2) ≠ 1)
    apply g
    exact h
  have hz : b 1 = 0 := nativeSameFFiniteCechTupleOFaceValue_zero f y v 1
    (nativeSameFFiniteCechAlternatingTuple_of_repeat x _ hv)
  change (∑ j : Fin 3, (-1 : ℤ) ^ (j : ℕ) • b j) = 0
  rw [Fin.sum_univ_three]
  change (1 : ℤ) • b 0 + (-1 : ℤ) • b 1 + (1 : ℤ) • b 2 = 0
  simp only [hb, hz, one_smul, neg_smul, neg_zero, add_zero, neg_add_cancel]

#print axioms nativeSameFFiniteCechTupleODeltaOne_repeatOuter
end HigherReconstruction.D5ActualAffine
end
