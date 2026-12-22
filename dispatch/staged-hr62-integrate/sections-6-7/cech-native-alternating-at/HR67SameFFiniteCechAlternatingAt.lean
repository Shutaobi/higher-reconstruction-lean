import HigherReconstruction.HR67SameFFiniteCechOrderedIndex
import HigherReconstruction.HR67SameFCanonicalCechFrame
import Mathlib.GroupTheory.Perm.Sign

/-! The signed extension on an enumeration of one actual intersection of
the original finite cover. This is the unchanged old structure section
carrier; only the indices are permuted. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
universe u

abbrev NativeSameFFiniteCechOSections (X : Scheme.{u}) [CompactSpace X]
    (s : Finset (Fin (nativeSameFFiniteAffineSize X))) : Type u :=
  NativeSameFSectionSlot (nativeSameFFiniteAffineOpen X) (nativeStructureModule X) s

variable {X : Scheme.{u}} [CompactSpace X] {n : ℕ}

def nativeSameFFiniteCechAlternatingAt
    (x : Slots (NativeSameFFiniteCechOSections X) n)
    (s : Intersection (nativeSameFFiniteAffineSize X) n)
    (t : Fin (n + 1) ≃ ↥s.val) : NativeSameFFiniteCechOSections X s.val :=
  (Equiv.Perm.sign (t.trans (s.val.orderIsoOfFin s.property).toEquiv.symm) : ℤ) • x s

theorem nativeSameFFiniteCechAlternatingAt_ordered
    (x : Slots (NativeSameFFiniteCechOSections X) n)
    (s : Intersection (nativeSameFFiniteAffineSize X) n) :
    nativeSameFFiniteCechAlternatingAt x s (s.val.orderIsoOfFin s.property).toEquiv = x s := by
  let e := (s.val.orderIsoOfFin s.property).toEquiv
  have h : e.trans e.symm = Equiv.refl (Fin (n + 1)) := by
    apply Equiv.ext
    intro i
    exact e.symm_apply_apply i
  change (Equiv.Perm.sign (e.trans e.symm) : ℤ) • x s = x s
  simpa only [h, Equiv.Perm.sign_refl] using (one_smul ℤ (x s))

theorem nativeSameFFiniteCechAlternatingAt_permute
    (x : Slots (NativeSameFFiniteCechOSections X) n)
    (s : Intersection (nativeSameFFiniteAffineSize X) n)
    (t : Fin (n + 1) ≃ ↥s.val) (p : Equiv.Perm (Fin (n + 1))) :
    nativeSameFFiniteCechAlternatingAt x s (p.trans t) =
      (Equiv.Perm.sign p : ℤ) • nativeSameFFiniteCechAlternatingAt x s t := by
  let e := (s.val.orderIsoOfFin s.property).toEquiv
  let q : Equiv.Perm (Fin (n + 1)) := t.trans e.symm
  have h : (p.trans t).trans e.symm = p.trans q := by
    apply Equiv.ext
    intro i
    rfl
  change (Equiv.Perm.sign ((p.trans t).trans e.symm) : ℤ) • x s =
    (Equiv.Perm.sign p : ℤ) • ((Equiv.Perm.sign q : ℤ) • x s)
  rw [h, Equiv.Perm.sign_trans]
  change ((Equiv.Perm.sign q : ℤ) * (Equiv.Perm.sign p : ℤ)) • x s =
    (Equiv.Perm.sign p : ℤ) • ((Equiv.Perm.sign q : ℤ) • x s)
  rw [mul_comm (Equiv.Perm.sign q : ℤ) (Equiv.Perm.sign p : ℤ), mul_smul]

#print axioms nativeSameFFiniteCechAlternatingAt
#print axioms nativeSameFFiniteCechAlternatingAt_ordered
#print axioms nativeSameFFiniteCechAlternatingAt_permute
end HigherReconstruction.D5ActualAffine
end
