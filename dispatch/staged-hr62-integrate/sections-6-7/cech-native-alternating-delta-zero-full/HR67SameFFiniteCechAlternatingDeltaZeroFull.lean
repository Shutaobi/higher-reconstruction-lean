import HigherReconstruction.HR67SameFFiniteCechAlternatingTupleFace
import HigherReconstruction.HR67SameFFiniteCechAlternatingDeltaZero
import HigherReconstruction.HR67SameFFiniteCechAlternatingDeltaZeroRepeat
import Mathlib.Tactic.FinCases

/-! The ordered degree-zero differential commutes with the alternating
extension on every literal pair of indices of the same cover. The
injective and repeated cases both keep the old O-section restrictions. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open scoped BigOperators
universe u
variable {X : Scheme.{u}} [CompactSpace X] {R : CommRingCat.{u}}

theorem nativeSameFFiniteCechAlternatingDeltaZero_full (f : X ⟶ Spec R)
    (x : Slots (NativeSameFFiniteCechOSections X) 0)
    (v : Fin 2 → Fin (nativeSameFFiniteAffineSize X)) :
    nativeSameFFiniteCechAlternatingTuple (nativeSameFFiniteCechOriginalODelta f 0 x) v =
      nativeSameFFiniteCechTupleODelta f (fun w => nativeSameFFiniteCechAlternatingTuple x w) v := by
  by_cases hv : Function.Injective v
  · let s := nativeSameFFiniteCechInjectiveTupleIndex X 1 v hv
    let t := nativeSameFFiniteCechInjectiveTupleEnumeration X 1 v hv
    let y : NativeSameFFiniteCechOTupleSlots X 0 := fun w =>
      nativeSameFFiniteCechAlternatingTuple x w
    calc
      nativeSameFFiniteCechAlternatingTuple (nativeSameFFiniteCechOriginalODelta f 0 x) v =
          nativeSameFFiniteCechAlternatingAt (nativeSameFFiniteCechOriginalODelta f 0 x) s t :=
        nativeSameFFiniteCechAlternatingTuple_of_injective _ v hv
      _ = ∑ j : Fin 2, (-1 : ℤ) ^ (j : ℕ) •
          nativeSameFFiniteCechOriginalOFaceRestriction f s (t j)
            (nativeSameFFiniteCechAlternatingAt x (face s (t j))
              (nativeSameFFiniteCechEnumeratedFace (X := X) s t j)) :=
        nativeSameFFiniteCechAlternatingDeltaZero f x s t
      _ = nativeSameFFiniteCechTupleODelta f y v := by
        unfold nativeSameFFiniteCechTupleODelta
        apply Finset.sum_congr rfl
        intro j _
        exact congrArg (fun w : NativeSameFFiniteCechOSections X (Finset.univ.image v) =>
          (-1 : ℤ) ^ (j : ℕ) • w) (nativeSameFFiniteCechAlternatingTuple_read_face f x v hv j).symm
  · have h : v 0 = v 1 := by
      by_contra hne
      apply hv
      intro i j hij
      fin_cases i <;> fin_cases j
      · rfl
      · exact (hne hij).elim
      · exact (hne hij.symm).elim
      · rfl
    exact nativeSameFFiniteCechAlternatingDeltaZero_repeat f x v h

#print axioms nativeSameFFiniteCechAlternatingDeltaZero_full
end HigherReconstruction.D5ActualAffine
end
