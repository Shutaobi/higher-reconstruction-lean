import HigherReconstruction.HR67SameFFiniteCechTupleORows
import HigherReconstruction.HR67SameFFiniteCechAlternatingTuple

/-! Restrict a full tuple cochain to the increasing original tuples.
The only transport is equality of its actual finite support, so the
old section carrier is unchanged. This reads back the exact extension. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
universe u
variable {X : Scheme.{u}} [CompactSpace X] {R : CommRingCat.{u}} {n : ℕ}

def nativeSameFFiniteCechTupleOrderedRead (x : NativeSameFFiniteCechOTupleSlots X n) :
    Slots (NativeSameFFiniteCechOSections X) n := fun s =>
  let e := nativeSameFFiniteCechOrderedIndexEquiv X n
  cast (congrArg (fun t : Intersection (nativeSameFFiniteAffineSize X) n =>
    NativeSameFFiniteCechOSections X t.val) (e.apply_symm_apply s))
    (x (fun j => e.symm s j))

private theorem nativeSameFFiniteCechTupleOrderedRead_cast_eq
    (x : NativeSameFFiniteCechOTupleSlots X n)
    {v w : Fin (n + 1) ↪o Fin (nativeSameFFiniteAffineSize X)} (h : v = w)
    (g : NativeSameFFiniteCechOSections X ((nativeSameFFiniteCechOrderedIndexEquiv X n) v).val =
      NativeSameFFiniteCechOSections X ((nativeSameFFiniteCechOrderedIndexEquiv X n) w).val) :
    cast g (x (fun j => v j)) = x (fun j => w j) := by
  subst w
  rfl

theorem nativeSameFFiniteCechTupleOrderedRead_apply_sorted
    (x : NativeSameFFiniteCechOTupleSlots X n)
    (v : Fin (n + 1) ↪o Fin (nativeSameFFiniteAffineSize X)) :
    nativeSameFFiniteCechTupleOrderedRead x ((nativeSameFFiniteCechOrderedIndexEquiv X n) v) =
      x (fun j => v j) := by
  let e := nativeSameFFiniteCechOrderedIndexEquiv X n
  exact nativeSameFFiniteCechTupleOrderedRead_cast_eq x (e.symm_apply_apply v)
    (congrArg (fun t : Intersection (nativeSameFFiniteAffineSize X) n =>
      NativeSameFFiniteCechOSections X t.val) (e.apply_symm_apply (e v)))

theorem nativeSameFFiniteCechTupleOrderedRead_alternating
    (x : Slots (NativeSameFFiniteCechOSections X) n) :
    nativeSameFFiniteCechTupleOrderedRead (fun v => nativeSameFFiniteCechAlternatingTuple x v) =
      x := by
  funext s
  obtain ⟨v, rfl⟩ := (nativeSameFFiniteCechOrderedIndexEquiv X n).surjective s
  exact (nativeSameFFiniteCechTupleOrderedRead_apply_sorted
    (fun w => nativeSameFFiniteCechAlternatingTuple x w) v).trans
      (nativeSameFFiniteCechAlternatingTuple_increasing x v)

def nativeSameFFiniteCechTupleOrderedReadLinear (f : X ⟶ Spec R) (n : ℕ) :
    letI : ∀ s, Module R (NativeSameFFiniteCechOSections X s) :=
      nativeSameFSectionSlotModule f (nativeSameFFiniteAffineOpen X) (nativeStructureModule X)
    NativeSameFFiniteCechOTupleSlots X n →ₗ[R] Slots (NativeSameFFiniteCechOSections X) n := by
  letI : ∀ s, Module R (NativeSameFFiniteCechOSections X s) :=
    nativeSameFSectionSlotModule f (nativeSameFFiniteAffineOpen X) (nativeStructureModule X)
  refine { toFun := nativeSameFFiniteCechTupleOrderedRead, map_add' := ?_, map_smul' := ?_ }
  · intro x y
    funext s
    obtain ⟨v, rfl⟩ := (nativeSameFFiniteCechOrderedIndexEquiv X n).surjective s
    simp only [Pi.add_apply, nativeSameFFiniteCechTupleOrderedRead_apply_sorted]
  · intro a x
    funext s
    obtain ⟨v, rfl⟩ := (nativeSameFFiniteCechOrderedIndexEquiv X n).surjective s
    change nativeSameFFiniteCechTupleOrderedRead (a • x)
        ((nativeSameFFiniteCechOrderedIndexEquiv X n) v) =
      a • nativeSameFFiniteCechTupleOrderedRead x ((nativeSameFFiniteCechOrderedIndexEquiv X n) v)
    simp only [nativeSameFFiniteCechTupleOrderedRead_apply_sorted, Pi.smul_apply]

#print axioms nativeSameFFiniteCechTupleOrderedRead
#print axioms nativeSameFFiniteCechTupleOrderedRead_apply_sorted
#print axioms nativeSameFFiniteCechTupleOrderedRead_alternating
#print axioms nativeSameFFiniteCechTupleOrderedReadLinear
end HigherReconstruction.D5ActualAffine
end
