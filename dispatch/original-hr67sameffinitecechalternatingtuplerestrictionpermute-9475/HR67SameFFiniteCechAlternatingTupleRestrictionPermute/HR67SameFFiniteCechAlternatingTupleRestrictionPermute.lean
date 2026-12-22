import HigherReconstruction.HR67SameFFiniteCechTupleORows
import HigherReconstruction.HR67SameFFiniteCechAlternatingTuple

/-! An injective tuple and its re-enumeration are evaluated with the
same old O restriction. The support transport is explicit, so the
permutation sign is the only change in the coefficient. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
universe u
variable {X : Scheme.{u}} [CompactSpace X] {R : CommRingCat.{u}} {n : ℕ}

private theorem nativeSameFCechEnumeration_image
    (s : Intersection (nativeSameFFiniteAffineSize X) n) (t : Fin (n + 1) ≃ ↥s.val) :
    Finset.univ.image (fun j => (t j).val) = s.val := by
  ext a
  constructor
  · intro h
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp h
    exact (t j).property
  · intro h
    obtain ⟨j, hj⟩ := t.surjective ⟨a, h⟩
    exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, congrArg Subtype.val hj⟩

private theorem nativeSameFCechEnumeration_cast_val
    {s s' : Intersection (nativeSameFFiniteAffineSize X) n}
    (h : s = s') (t : Fin (n + 1) ≃ ↥s.val) (j : Fin (n + 1)) :
    ((cast (congrArg (fun w : Intersection (nativeSameFFiniteAffineSize X) n =>
      Fin (n + 1) ≃ ↥w.val) h) t) j).val = (t j).val := by
  subst s'
  rfl

private theorem nativeSameFCechAlternatingRestriction_cast (f : X ⟶ Spec R)
    (x : Slots (NativeSameFFiniteCechOSections X) n)
    {s s' : Intersection (nativeSameFFiniteAffineSize X) n} (h : s = s')
    (t : Fin (n + 1) ≃ ↥s.val) {z : Finset (Fin (nativeSameFFiniteAffineSize X))}
    (a : s.val ⊆ z) (a' : s'.val ⊆ z) :
    nativeSameFFiniteCechTupleORestriction f a (nativeSameFFiniteCechAlternatingAt x s t) =
      nativeSameFFiniteCechTupleORestriction f a'
        (nativeSameFFiniteCechAlternatingAt x s'
          (cast (congrArg (fun w : Intersection (nativeSameFFiniteAffineSize X) n =>
            Fin (n + 1) ≃ ↥w.val) h) t)) := by
  subst s'
  rfl

theorem nativeSameFFiniteCechAlternatingTuple_read_enumeration (f : X ⟶ Spec R)
    (x : Slots (NativeSameFFiniteCechOSections X) n)
    (v : Fin (n + 2) → Fin (nativeSameFFiniteAffineSize X))
    (s : Intersection (nativeSameFFiniteAffineSize X) n) (t : Fin (n + 1) ≃ ↥s.val)
    (a : Finset.univ.image (fun j => (t j).val) ⊆ Finset.univ.image v)
    (a' : s.val ⊆ Finset.univ.image v) :
    nativeSameFFiniteCechTupleORead f (fun w => nativeSameFFiniteCechAlternatingTuple x w)
        v (fun j => (t j).val) a =
      nativeSameFFiniteCechTupleORestriction f a' (nativeSameFFiniteCechAlternatingAt x s t) := by
  let u : Fin (n + 1) → Fin (nativeSameFFiniteAffineSize X) := fun j => (t j).val
  have hu : Function.Injective u := fun _ _ h => t.injective (Subtype.ext h)
  let z := nativeSameFFiniteCechInjectiveTupleIndex X n u hu
  let e := nativeSameFFiniteCechInjectiveTupleEnumeration X n u hu
  have h : z = s := Subtype.ext (nativeSameFCechEnumeration_image s t)
  have ht :
      cast (congrArg (fun w : Intersection (nativeSameFFiniteAffineSize X) n =>
        Fin (n + 1) ≃ ↥w.val) h) e = t := by
    apply Equiv.ext
    intro j
    apply Subtype.ext
    exact nativeSameFCechEnumeration_cast_val h e j
  change nativeSameFFiniteCechTupleORestriction f a (nativeSameFFiniteCechAlternatingTuple x u) =
    nativeSameFFiniteCechTupleORestriction f a' (nativeSameFFiniteCechAlternatingAt x s t)
  rw [nativeSameFFiniteCechAlternatingTuple_of_injective x u hu]
  exact (nativeSameFCechAlternatingRestriction_cast f x h e a a').trans
    (congrArg (fun b => nativeSameFFiniteCechTupleORestriction f a'
      (nativeSameFFiniteCechAlternatingAt x s b)) ht)

theorem nativeSameFFiniteCechAlternatingTuple_read_permute (f : X ⟶ Spec R)
    (x : Slots (NativeSameFFiniteCechOSections X) n)
    (v : Fin (n + 2) → Fin (nativeSameFFiniteAffineSize X))
    (u : Fin (n + 1) → Fin (nativeSameFFiniteAffineSize X))
    (p : Equiv.Perm (Fin (n + 1))) (hu : Function.Injective u)
    (a : Finset.univ.image (fun j => u (p j)) ⊆ Finset.univ.image v)
    (a' : Finset.univ.image u ⊆ Finset.univ.image v) :
    nativeSameFFiniteCechTupleORead f (fun w => nativeSameFFiniteCechAlternatingTuple x w)
        v (fun j => u (p j)) a =
      (Equiv.Perm.sign p : ℤ) •
        nativeSameFFiniteCechTupleORead f (fun w => nativeSameFFiniteCechAlternatingTuple x w)
          v u a' := by
  let s := nativeSameFFiniteCechInjectiveTupleIndex X n u hu
  let t := nativeSameFFiniteCechInjectiveTupleEnumeration X n u hu
  have h := nativeSameFFiniteCechAlternatingTuple_read_enumeration f x v s (p.trans t) a a'
  have h' := nativeSameFFiniteCechAlternatingTuple_read_enumeration f x v s t a' a'
  change nativeSameFFiniteCechTupleORead f (fun w => nativeSameFFiniteCechAlternatingTuple x w)
      v (fun j => u (p j)) a =
    nativeSameFFiniteCechTupleORestriction f a' (nativeSameFFiniteCechAlternatingAt x s (p.trans t)) at h
  change nativeSameFFiniteCechTupleORead f (fun w => nativeSameFFiniteCechAlternatingTuple x w)
      v u a' =
    nativeSameFFiniteCechTupleORestriction f a' (nativeSameFFiniteCechAlternatingAt x s t) at h'
  rw [h, h', nativeSameFFiniteCechAlternatingAt_permute]
  letI : ∀ w, Module R (NativeSameFFiniteCechOSections X w) :=
    nativeSameFSectionSlotModule f (nativeSameFFiniteAffineOpen X) (nativeStructureModule X)
  exact map_zsmul
    ((nativeSameFCechSectionRestrictions f (nativeSameFFiniteAffineOpen X)
      (nativeStructureModule X)).asStrict.restrict a') _ _

#print axioms nativeSameFFiniteCechAlternatingTuple_read_enumeration
#print axioms nativeSameFFiniteCechAlternatingTuple_read_permute
end HigherReconstruction.D5ActualAffine
end
