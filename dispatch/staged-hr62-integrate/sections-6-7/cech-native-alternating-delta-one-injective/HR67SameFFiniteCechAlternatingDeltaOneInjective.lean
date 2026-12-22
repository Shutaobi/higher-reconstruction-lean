import HigherReconstruction.HR67SameFFiniteCechEnumeratedFacePermutation
import HigherReconstruction.HR67SameFFiniteCechOrderedDifferential

/-! Degree-one Čech differential on an injective enumeration of the
same old triple. Original O restrictions are unchanged. The signs
compare by deleting the same position before and after re-enumeration. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open scoped BigOperators
universe u

private theorem nativeSameFCechFinThree_minorSum {A : Type u} [AddCommGroup A]
    (p : Equiv.Perm (Fin 3)) (z : Fin 3 → A) :
    (∑ j : Fin 3, (-1 : ℤ) ^ (j : ℕ) •
      ((Equiv.Perm.sign (nativeCechPermutationMinor (n := 2) p j) : ℤ) • z (p j))) =
      (Equiv.Perm.sign p : ℤ) • (∑ j : Fin 3, (-1 : ℤ) ^ (j : ℕ) • z j) := by
  calc
    (∑ j : Fin 3, (-1 : ℤ) ^ (j : ℕ) •
        ((Equiv.Perm.sign (nativeCechPermutationMinor (n := 2) p j) : ℤ) • z (p j))) =
        ∑ j : Fin 3, ((Equiv.Perm.sign p : ℤ) * (-1 : ℤ) ^ (p j : ℕ)) • z (p j) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [← mul_smul, nativeCechPermutationMinor_sign (n := 2) p j]
    _ = (Equiv.Perm.sign p : ℤ) • (∑ j : Fin 3, (-1 : ℤ) ^ (p j : ℕ) • z (p j)) := by
      simp only [mul_smul, Finset.smul_sum]
    _ = _ := congrArg (fun y : A => (Equiv.Perm.sign p : ℤ) • y)
      (Fintype.sum_equiv p _ _ (fun _ => rfl))

variable {X : Scheme.{u}} [CompactSpace X] {R : CommRingCat.{u}}

theorem nativeSameFFiniteCechAlternatingDeltaOneInjective (f : X ⟶ Spec R)
    (x : Slots (NativeSameFFiniteCechOSections X) 1)
    (s : Intersection (nativeSameFFiniteAffineSize X) 2) (t : Fin 3 ≃ ↥s.val) :
    nativeSameFFiniteCechAlternatingAt (nativeSameFFiniteCechOriginalODelta f 1 x) s t =
      ∑ j : Fin 3, (-1 : ℤ) ^ (j : ℕ) •
        nativeSameFFiniteCechOriginalOFaceRestriction f s (t j)
          (nativeSameFFiniteCechAlternatingAt x (face s (t j))
            (nativeSameFFiniteCechEnumeratedFace (X := X) s t j)) := by
  let e : Fin 3 ≃ ↥s.val := (s.val.orderIsoOfFin s.property).toEquiv
  let p : Equiv.Perm (Fin 3) := t.trans e.symm
  let z : Fin 3 → NativeSameFFiniteCechOSections X s.val := fun j =>
    nativeSameFFiniteCechOriginalOFaceRestriction f s (e j) (x (face s (e j)))
  have ht : p.trans e = t := by
    apply Equiv.ext
    intro j
    exact e.apply_symm_apply (t j)
  have hterm (j : Fin 3) :
      nativeSameFFiniteCechOriginalOFaceRestriction f s (e (p j))
        (nativeSameFFiniteCechAlternatingAt x (face s (e (p j)))
          (nativeSameFFiniteCechEnumeratedFace (X := X) s (p.trans e) j)) =
        (Equiv.Perm.sign (nativeCechPermutationMinor (n := 2) p j) : ℤ) • z (p j) := by
    have ho :
        nativeSameFFiniteCechEnumeratedFace (X := X) s e (p j) =
          ((face s (e (p j))).val.orderIsoOfFin (face s (e (p j))).property).toEquiv :=
      nativeSameFFiniteCechEnumeratedFace_ordered (X := X) s (p j)
    rw [nativeSameFFiniteCechEnumeratedFace_permute (X := X) s e p j,
      nativeSameFFiniteCechAlternatingAt_permute, ho, nativeSameFFiniteCechAlternatingAt_ordered]
    letI : ∀ v, Module R (NativeSameFFiniteCechOSections X v) :=
      nativeSameFSectionSlotModule f (nativeSameFFiniteAffineOpen X) (nativeStructureModule X)
    exact map_zsmul ((nativeSameFCechSectionRestrictions f (nativeSameFFiniteAffineOpen X)
      (nativeStructureModule X)).asStrict.edges s.val (e (p j))) _ _
  have hp :
      nativeSameFFiniteCechAlternatingAt (nativeSameFFiniteCechOriginalODelta f 1 x) s t =
        (Equiv.Perm.sign p : ℤ) • nativeSameFFiniteCechOriginalODelta f 1 x s := by
    rw [← ht, nativeSameFFiniteCechAlternatingAt_permute, nativeSameFFiniteCechAlternatingAt_ordered]
  have hd : nativeSameFFiniteCechOriginalODelta f 1 x s =
      ∑ j : Fin 3, (-1 : ℤ) ^ (j : ℕ) • z j :=
    nativeSameFFiniteCechOriginalODelta_ordered f 1 x s
  calc
    _ = (Equiv.Perm.sign p : ℤ) • nativeSameFFiniteCechOriginalODelta f 1 x s := hp
    _ = (Equiv.Perm.sign p : ℤ) • (∑ j : Fin 3, (-1 : ℤ) ^ (j : ℕ) • z j) :=
      congrArg (fun v : NativeSameFFiniteCechOSections X s.val => (Equiv.Perm.sign p : ℤ) • v) hd
    _ = ∑ j : Fin 3, (-1 : ℤ) ^ (j : ℕ) •
        ((Equiv.Perm.sign (nativeCechPermutationMinor (n := 2) p j) : ℤ) • z (p j)) :=
      (nativeSameFCechFinThree_minorSum p z).symm
    _ = _ := by
      rw [← ht]
      apply Finset.sum_congr rfl
      intro j _
      exact congrArg (fun v : NativeSameFFiniteCechOSections X s.val => (-1 : ℤ) ^ (j : ℕ) • v)
        (hterm j).symm

#print axioms nativeSameFCechFinThree_minorSum
#print axioms nativeSameFFiniteCechAlternatingDeltaOneInjective
end HigherReconstruction.D5ActualAffine
end
