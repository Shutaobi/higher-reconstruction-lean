import HigherReconstruction.HR67SameFFiniteCechEnumeratedFace
import HigherReconstruction.HR67SameFFiniteCechOrderedSign

/-! The original O differential in the increasing enumeration of a slot.
The sum is reindexed through the actual finite face type; each old sign
and each old restriction are retained. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open scoped BigOperators
universe u
variable {X : Scheme.{u}} [CompactSpace X] {R : CommRingCat.{u}}

abbrev nativeSameFFiniteCechOriginalODelta (f : X ⟶ Spec R) (n : ℕ) :
    Slots (NativeSameFFiniteCechOSections X) n → Slots (NativeSameFFiniteCechOSections X) (n + 1) :=
  letI : ∀ v, Module R (NativeSameFFiniteCechOSections X v) :=
    nativeSameFSectionSlotModule f (nativeSameFFiniteAffineOpen X) (nativeStructureModule X)
  fun x => delta
    (nativeSameFCechSectionRestrictions f (nativeSameFFiniteAffineOpen X)
      (nativeStructureModule X)).asStrict.edges n x

theorem nativeSameFFiniteCechOriginalODelta_ordered (f : X ⟶ Spec R) (n : ℕ)
    (x : Slots (NativeSameFFiniteCechOSections X) n)
    (s : Intersection (nativeSameFFiniteAffineSize X) (n + 1)) :
    nativeSameFFiniteCechOriginalODelta f n x s =
      ∑ j : Fin (n + 2), (-1 : ℤ) ^ (j : ℕ) •
        nativeSameFFiniteCechOriginalOFaceRestriction f s (s.val.orderIsoOfFin s.property j)
          (x (face s (s.val.orderIsoOfFin s.property j))) := by
  letI : ∀ v, Module R (NativeSameFFiniteCechOSections X v) :=
    nativeSameFSectionSlotModule f (nativeSameFFiniteAffineOpen X) (nativeStructureModule X)
  let e : Fin (n + 2) ≃ Face s.val := (s.val.orderIsoOfFin s.property).toEquiv
  let E := nativeSameFFiniteCechOrderedIndexEquiv X (n + 1)
  let v := E.symm s
  have hs : E v = s := E.apply_symm_apply s
  have hz (j : Fin (n + 2)) : sign s.val (e j).val = (-1 : ℤ) ^ (j : ℕ) := by
    have h := nativeSameFFiniteCechOrderedIndex_sign X (n + 1) v j
    change sign (E v).val (e j).val = (-1 : ℤ) ^ (j : ℕ) at h
    rw [hs] at h
    exact h
  let b : Face s.val → NativeSameFFiniteCechOSections X s.val := fun i =>
    sign s.val i.val • nativeSameFFiniteCechOriginalOFaceRestriction f s i (x (face s i))
  have hsum : (∑ j : Fin (n + 2), b (e j)) = ∑ i : Face s.val, b i :=
    Fintype.sum_equiv e _ _ (fun _ => rfl)
  calc
    nativeSameFFiniteCechOriginalODelta f n x s = ∑ i : Face s.val, b i :=
      delta_apply
        (nativeSameFCechSectionRestrictions f (nativeSameFFiniteAffineOpen X)
          (nativeStructureModule X)).asStrict.edges n x s
    _ = ∑ j : Fin (n + 2), b (e j) := hsum.symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      change sign s.val (e j).val •
          nativeSameFFiniteCechOriginalOFaceRestriction f s (e j) (x (face s (e j))) =
        (-1 : ℤ) ^ (j : ℕ) •
          nativeSameFFiniteCechOriginalOFaceRestriction f s (e j) (x (face s (e j)))
      rw [hz j]

#print axioms nativeSameFFiniteCechOriginalODelta
#print axioms nativeSameFFiniteCechOriginalODelta_ordered
end HigherReconstruction.D5ActualAffine
end
