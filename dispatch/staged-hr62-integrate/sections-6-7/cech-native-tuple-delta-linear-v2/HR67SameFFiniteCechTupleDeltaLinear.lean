import HigherReconstruction.HR67SameFFiniteCechTupleORows

/-! The signed differential on literal tuples is R-linear on the old
section carriers. Each summand is the actual original restriction,
including for repetitions, with its usual integer sign. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open scoped BigOperators
universe u
variable {X : Scheme.{u}} [CompactSpace X] {R : CommRingCat.{u}}

def nativeSameFFiniteCechTupleODeltaLinear (f : X ⟶ Spec R) (n : ℕ) :
    letI : ∀ s, Module R (NativeSameFFiniteCechOSections X s) :=
      nativeSameFSectionSlotModule f (nativeSameFFiniteAffineOpen X) (nativeStructureModule X)
    NativeSameFFiniteCechOTupleSlots X n →ₗ[R] NativeSameFFiniteCechOTupleSlots X (n + 1) := by
  letI : ∀ s, Module R (NativeSameFFiniteCechOSections X s) :=
    nativeSameFSectionSlotModule f (nativeSameFFiniteAffineOpen X) (nativeStructureModule X)
  let D := (nativeSameFCechSectionRestrictions f (nativeSameFFiniteAffineOpen X)
    (nativeStructureModule X)).asStrict
  refine { toFun := (fun x v => nativeSameFFiniteCechTupleODelta f x v)
           map_add' := ?_
           map_smul' := ?_ }
  · intro x y
    funext v
    change nativeSameFFiniteCechTupleODelta f (x + y) v =
      nativeSameFFiniteCechTupleODelta f x v + nativeSameFFiniteCechTupleODelta f y v
    unfold nativeSameFFiniteCechTupleODelta
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    let w := nativeSameFFiniteCechTupleOFace v j
    let p : NativeSameFFiniteCechOSections X (Finset.univ.image w) →ₗ[R]
        NativeSameFFiniteCechOSections X (Finset.univ.image v) :=
      D.restrict (nativeSameFFiniteCechTupleOFace_subset v j)
    change (-1 : ℤ) ^ (j : ℕ) • p ((x + y) w) =
      (-1 : ℤ) ^ (j : ℕ) • p (x w) + (-1 : ℤ) ^ (j : ℕ) • p (y w)
    rw [Pi.add_apply, map_add, smul_add]
  · intro a x
    funext v
    change nativeSameFFiniteCechTupleODelta f (a • x) v =
      a • nativeSameFFiniteCechTupleODelta f x v
    unfold nativeSameFFiniteCechTupleODelta
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j _
    let w := nativeSameFFiniteCechTupleOFace v j
    let p : NativeSameFFiniteCechOSections X (Finset.univ.image w) →ₗ[R]
        NativeSameFFiniteCechOSections X (Finset.univ.image v) :=
      D.restrict (nativeSameFFiniteCechTupleOFace_subset v j)
    change (-1 : ℤ) ^ (j : ℕ) • p ((a • x) w) =
      a • ((-1 : ℤ) ^ (j : ℕ) • p (x w))
    rw [Pi.smul_apply, map_smul]
    exact SMulCommClass.smul_comm _ _ _

theorem nativeSameFFiniteCechTupleODeltaLinear_apply (f : X ⟶ Spec R) (n : ℕ)
    (x : NativeSameFFiniteCechOTupleSlots X n)
    (v : Fin (n + 2) → Fin (nativeSameFFiniteAffineSize X)) :
    nativeSameFFiniteCechTupleODeltaLinear f n x v =
      nativeSameFFiniteCechTupleODelta f x v := rfl

#print axioms nativeSameFFiniteCechTupleODeltaLinear
#print axioms nativeSameFFiniteCechTupleODeltaLinear_apply
end HigherReconstruction.D5ActualAffine
end
