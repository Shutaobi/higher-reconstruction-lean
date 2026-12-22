import HigherReconstruction.HR67SameFFiniteCechTupleORows
import HigherReconstruction.HR67SameFFiniteCechAlternatingTuple

/-! The alternating extension is R-linear for the scalar structure of the
original f on every actual section slot. The ordered and literal tuple
rows remain the same; a repeated tuple is still sent to zero. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
universe u
variable {X : Scheme.{u}} [CompactSpace X] {R : CommRingCat.{u}}

def nativeSameFFiniteCechAlternatingTupleLinear (f : X ⟶ Spec R) (n : ℕ) :
    letI : ∀ s, Module R (NativeSameFFiniteCechOSections X s) :=
      nativeSameFSectionSlotModule f (nativeSameFFiniteAffineOpen X) (nativeStructureModule X)
    Slots (NativeSameFFiniteCechOSections X) n →ₗ[R] NativeSameFFiniteCechOTupleSlots X n := by
  classical
  letI : ∀ s, Module R (NativeSameFFiniteCechOSections X s) :=
    nativeSameFSectionSlotModule f (nativeSameFFiniteAffineOpen X) (nativeStructureModule X)
  refine { toFun := (fun x v => nativeSameFFiniteCechAlternatingTuple x v)
           map_add' := ?_
           map_smul' := ?_ }
  · intro x y
    funext v
    change nativeSameFFiniteCechAlternatingTuple (x + y) v =
      nativeSameFFiniteCechAlternatingTuple x v + nativeSameFFiniteCechAlternatingTuple y v
    by_cases h : Function.Injective v
    · rw [nativeSameFFiniteCechAlternatingTuple_of_injective (x + y) v h,
        nativeSameFFiniteCechAlternatingTuple_of_injective x v h,
        nativeSameFFiniteCechAlternatingTuple_of_injective y v h]
      simp only [nativeSameFFiniteCechAlternatingAt, Pi.add_apply, smul_add]
    · rw [nativeSameFFiniteCechAlternatingTuple_of_repeat (x + y) v h,
        nativeSameFFiniteCechAlternatingTuple_of_repeat x v h,
        nativeSameFFiniteCechAlternatingTuple_of_repeat y v h, zero_add]
  · intro a x
    funext v
    change nativeSameFFiniteCechAlternatingTuple (a • x) v =
      a • nativeSameFFiniteCechAlternatingTuple x v
    by_cases h : Function.Injective v
    · rw [nativeSameFFiniteCechAlternatingTuple_of_injective (a • x) v h,
        nativeSameFFiniteCechAlternatingTuple_of_injective x v h]
      simp only [nativeSameFFiniteCechAlternatingAt, Pi.smul_apply]
      exact SMulCommClass.smul_comm _ _ _
    · rw [nativeSameFFiniteCechAlternatingTuple_of_repeat (a • x) v h,
        nativeSameFFiniteCechAlternatingTuple_of_repeat x v h, smul_zero]

theorem nativeSameFFiniteCechAlternatingTupleLinear_apply (f : X ⟶ Spec R) (n : ℕ)
    (x : Slots (NativeSameFFiniteCechOSections X) n)
    (v : Fin (n + 1) → Fin (nativeSameFFiniteAffineSize X)) :
    nativeSameFFiniteCechAlternatingTupleLinear f n x v =
      nativeSameFFiniteCechAlternatingTuple x v := rfl

#print axioms nativeSameFFiniteCechAlternatingTupleLinear
#print axioms nativeSameFFiniteCechAlternatingTupleLinear_apply
end HigherReconstruction.D5ActualAffine
end
