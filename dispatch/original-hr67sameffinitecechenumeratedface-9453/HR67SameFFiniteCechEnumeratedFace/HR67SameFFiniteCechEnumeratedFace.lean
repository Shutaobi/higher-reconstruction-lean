import HigherReconstruction.HR67SameFFiniteCechAlternatingAt

/-! Delete one position of an enumeration of an original Čech support.
The coefficient and its restriction are those of the original O-sections,
and the remaining positions map by the literal Fin.succAbove. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
universe u
variable {X : Scheme.{u}} [CompactSpace X] {R : CommRingCat.{u}} {n : ℕ}

def nativeSameFFiniteCechEnumeratedFace
    (s : Intersection (nativeSameFFiniteAffineSize X) (n + 1))
    (t : Fin (n + 2) ≃ ↥s.val) (j : Fin (n + 2)) :
    Fin (n + 1) ≃ ↥(face s (t j)).val := by
  let g : Fin (n + 1) → ↥(face s (t j)).val := fun k =>
    ⟨(t (j.succAbove k)).val, by
      change (t (j.succAbove k)).val ∈ s.val.erase (t j).val
      exact Finset.mem_erase.mpr
        ⟨fun h => Fin.succAbove_ne j k (t.injective (Subtype.ext h)),
          (t (j.succAbove k)).property⟩⟩
  apply Equiv.ofBijective g
  constructor
  · intro i k h
    have hval : (t (j.succAbove i)).val = (t (j.succAbove k)).val :=
      congrArg (fun y : ↥(face s (t j)).val => y.val) h
    exact (Fin.strictMono_succAbove j).injective (t.injective (Subtype.ext hval))
  · intro y
    have hy : y.val ∈ s.val.erase (t j).val := y.property
    obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hy
    obtain ⟨k, hk⟩ := t.surjective ⟨y.val, hm⟩
    have he : (t k).val = y.val := congrArg Subtype.val hk
    have hkj : k ≠ j := fun h => hne (he.symm.trans (congrArg (fun p => (t p).val) h))
    obtain ⟨l, hl⟩ := Fin.exists_succAbove_eq hkj
    refine ⟨l, Subtype.ext ?_⟩
    exact (congrArg (fun p => (t p).val) hl).trans he

theorem nativeSameFFiniteCechEnumeratedFace_apply
    (s : Intersection (nativeSameFFiniteAffineSize X) (n + 1))
    (t : Fin (n + 2) ≃ ↥s.val) (j : Fin (n + 2)) (k : Fin (n + 1)) :
    ((nativeSameFFiniteCechEnumeratedFace s t j) k).val = (t (j.succAbove k)).val :=
  rfl

abbrev nativeSameFFiniteCechOriginalOFaceRestriction (f : X ⟶ Spec R)
    (s : Intersection (nativeSameFFiniteAffineSize X) (n + 1)) (i : Face s.val) :
    NativeSameFFiniteCechOSections X (face s i).val → NativeSameFFiniteCechOSections X s.val :=
  letI : ∀ v, Module R (NativeSameFFiniteCechOSections X v) :=
    nativeSameFSectionSlotModule f (nativeSameFFiniteAffineOpen X) (nativeStructureModule X)
  fun a => (nativeSameFCechSectionRestrictions f (nativeSameFFiniteAffineOpen X)
    (nativeStructureModule X)).asStrict.edges s.val i a

#print axioms nativeSameFFiniteCechEnumeratedFace
#print axioms nativeSameFFiniteCechEnumeratedFace_apply
#print axioms nativeSameFFiniteCechOriginalOFaceRestriction
end HigherReconstruction.D5ActualAffine
end
