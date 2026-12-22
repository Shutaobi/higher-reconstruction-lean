import HigherReconstruction.HR67SameFFiniteCechAlternatingAt

/-! Literal tuple cochains on the old finite cover. Tuple repetitions
retain their actual intersection; every face uses the original O-section
restriction on the induced inclusion of finite supports. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open scoped BigOperators
universe u

abbrev NativeSameFFiniteCechOTupleSlots (X : Scheme.{u}) [CompactSpace X] (n : ℕ) :=
  (v : Fin (n + 1) → Fin (nativeSameFFiniteAffineSize X)) →
    NativeSameFFiniteCechOSections X (Finset.univ.image v)

variable {X : Scheme.{u}} [CompactSpace X] {R : CommRingCat.{u}} {n : ℕ}

abbrev nativeSameFFiniteCechTupleOFace
    (v : Fin (n + 2) → Fin (nativeSameFFiniteAffineSize X)) (j : Fin (n + 2)) :
    Fin (n + 1) → Fin (nativeSameFFiniteAffineSize X) :=
  fun k => v (j.succAbove k)

theorem nativeSameFFiniteCechTupleOFace_subset
    (v : Fin (n + 2) → Fin (nativeSameFFiniteAffineSize X)) (j : Fin (n + 2)) :
    Finset.univ.image (nativeSameFFiniteCechTupleOFace v j) ⊆ Finset.univ.image v := by
  intro a h
  obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp h
  exact Finset.mem_image.mpr ⟨j.succAbove k, Finset.mem_univ _, rfl⟩

abbrev nativeSameFFiniteCechTupleORestriction (f : X ⟶ Spec R)
    {s t : Finset (Fin (nativeSameFFiniteAffineSize X))} (a : s ⊆ t) :
    NativeSameFFiniteCechOSections X s → NativeSameFFiniteCechOSections X t :=
  letI : ∀ u, Module R (NativeSameFFiniteCechOSections X u) :=
    nativeSameFSectionSlotModule f (nativeSameFFiniteAffineOpen X) (nativeStructureModule X)
  fun b =>
    (nativeSameFCechSectionRestrictions f (nativeSameFFiniteAffineOpen X)
      (nativeStructureModule X)).asStrict.restrict a b

abbrev nativeSameFFiniteCechTupleORead (f : X ⟶ Spec R)
    (x : NativeSameFFiniteCechOTupleSlots X n)
    (v : Fin (n + 2) → Fin (nativeSameFFiniteAffineSize X))
    (w : Fin (n + 1) → Fin (nativeSameFFiniteAffineSize X))
    (a : Finset.univ.image w ⊆ Finset.univ.image v) :
    NativeSameFFiniteCechOSections X (Finset.univ.image v) :=
  nativeSameFFiniteCechTupleORestriction f a (x w)

abbrev nativeSameFFiniteCechTupleOFaceValue (f : X ⟶ Spec R)
    (x : NativeSameFFiniteCechOTupleSlots X n)
    (v : Fin (n + 2) → Fin (nativeSameFFiniteAffineSize X)) (j : Fin (n + 2)) :
    NativeSameFFiniteCechOSections X (Finset.univ.image v) :=
  nativeSameFFiniteCechTupleORead f x v (nativeSameFFiniteCechTupleOFace v j)
    (nativeSameFFiniteCechTupleOFace_subset v j)

def nativeSameFFiniteCechTupleODelta (f : X ⟶ Spec R)
    (x : NativeSameFFiniteCechOTupleSlots X n)
    (v : Fin (n + 2) → Fin (nativeSameFFiniteAffineSize X)) :
    NativeSameFFiniteCechOSections X (Finset.univ.image v) :=
  ∑ j : Fin (n + 2), (-1 : ℤ) ^ (j : ℕ) • nativeSameFFiniteCechTupleOFaceValue f x v j

theorem nativeSameFFiniteCechTupleORead_congr (f : X ⟶ Spec R)
    (x : NativeSameFFiniteCechOTupleSlots X n)
    (v : Fin (n + 2) → Fin (nativeSameFFiniteAffineSize X))
    {w w' : Fin (n + 1) → Fin (nativeSameFFiniteAffineSize X)}
    (a : Finset.univ.image w ⊆ Finset.univ.image v)
    (a' : Finset.univ.image w' ⊆ Finset.univ.image v) (h : w = w') :
    nativeSameFFiniteCechTupleORead f x v w a =
      nativeSameFFiniteCechTupleORead f x v w' a' := by
  subst w'
  rfl

theorem nativeSameFFiniteCechTupleOFaceValue_congr (f : X ⟶ Spec R)
    (x : NativeSameFFiniteCechOTupleSlots X n)
    (v : Fin (n + 2) → Fin (nativeSameFFiniteAffineSize X)) {i j : Fin (n + 2)}
    (h : nativeSameFFiniteCechTupleOFace v i = nativeSameFFiniteCechTupleOFace v j) :
    nativeSameFFiniteCechTupleOFaceValue f x v i =
      nativeSameFFiniteCechTupleOFaceValue f x v j :=
  nativeSameFFiniteCechTupleORead_congr f x v _ _ h

theorem nativeSameFFiniteCechTupleOFaceValue_zero (f : X ⟶ Spec R)
    (x : NativeSameFFiniteCechOTupleSlots X n)
    (v : Fin (n + 2) → Fin (nativeSameFFiniteAffineSize X)) (j : Fin (n + 2))
    (h : x (nativeSameFFiniteCechTupleOFace v j) = 0) :
    nativeSameFFiniteCechTupleOFaceValue f x v j = 0 := by
  letI : ∀ u, Module R (NativeSameFFiniteCechOSections X u) :=
    nativeSameFSectionSlotModule f (nativeSameFFiniteAffineOpen X) (nativeStructureModule X)
  let p := (nativeSameFCechSectionRestrictions f (nativeSameFFiniteAffineOpen X)
    (nativeStructureModule X)).asStrict.restrict (nativeSameFFiniteCechTupleOFace_subset v j)
  change p (x (nativeSameFFiniteCechTupleOFace v j)) = 0
  rw [h, map_zero]

#print axioms nativeSameFFiniteCechTupleODelta
#print axioms nativeSameFFiniteCechTupleORead_congr
#print axioms nativeSameFFiniteCechTupleOFaceValue_congr
#print axioms nativeSameFFiniteCechTupleOFaceValue_zero
end HigherReconstruction.D5ActualAffine
end
