import HigherReconstruction.HR67SameFFiniteCechTupleORows
import HigherReconstruction.HR67SameFFiniteCechAlternatingTuple
import Mathlib.Algebra.BigOperators.Fin

/-! On a repeated original pair the two restrictions are literally the
same face value, and their first differential terms have opposite signs. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open scoped BigOperators
universe u
variable {X : Scheme.{u}} [CompactSpace X] {R : CommRingCat.{u}}

theorem nativeSameFFiniteCechTupleODeltaZero_repeat (f : X ⟶ Spec R)
    (x : NativeSameFFiniteCechOTupleSlots X 0)
    (v : Fin 2 → Fin (nativeSameFFiniteAffineSize X)) (h : v 0 = v 1) :
    nativeSameFFiniteCechTupleODelta f x v = 0 := by
  have hface : nativeSameFFiniteCechTupleOFace v 0 = nativeSameFFiniteCechTupleOFace v 1 := by
    funext i
    have hi : i = 0 := by
      apply Fin.ext
      have hb := i.isLt
      change i.val = 0
      omega
    subst i
    change v 1 = v 0
    exact h.symm
  have hsame := nativeSameFFiniteCechTupleOFaceValue_congr f x v hface
  change (∑ j : Fin 2, (-1 : ℤ) ^ (j : ℕ) • nativeSameFFiniteCechTupleOFaceValue f x v j) = 0
  rw [Fin.sum_univ_two]
  change (1 : ℤ) • nativeSameFFiniteCechTupleOFaceValue f x v 0 +
    (-1 : ℤ) • nativeSameFFiniteCechTupleOFaceValue f x v 1 = 0
  simp only [hsame, one_smul, neg_smul, add_neg_cancel]

theorem nativeSameFFiniteCechAlternatingDeltaZero_repeat (f : X ⟶ Spec R)
    (x : Slots (NativeSameFFiniteCechOSections X) 0)
    (v : Fin 2 → Fin (nativeSameFFiniteAffineSize X)) (h : v 0 = v 1) :
    letI : ∀ u, Module R (NativeSameFFiniteCechOSections X u) :=
      nativeSameFSectionSlotModule f (nativeSameFFiniteAffineOpen X) (nativeStructureModule X)
    nativeSameFFiniteCechAlternatingTuple
      (delta (nativeSameFCechSectionRestrictions f (nativeSameFFiniteAffineOpen X)
        (nativeStructureModule X)).asStrict.edges 0 x) v =
      nativeSameFFiniteCechTupleODelta f (fun w => nativeSameFFiniteCechAlternatingTuple x w) v := by
  letI : ∀ u, Module R (NativeSameFFiniteCechOSections X u) :=
    nativeSameFSectionSlotModule f (nativeSameFFiniteAffineOpen X) (nativeStructureModule X)
  have hv : ¬ Function.Injective v := fun j => (by decide : (0 : Fin 2) ≠ 1) (j h)
  rw [nativeSameFFiniteCechAlternatingTuple_of_repeat _ v hv]
  exact (nativeSameFFiniteCechTupleODeltaZero_repeat f _ v h).symm

#print axioms nativeSameFFiniteCechTupleODeltaZero_repeat
#print axioms nativeSameFFiniteCechAlternatingDeltaZero_repeat
end HigherReconstruction.D5ActualAffine
end
