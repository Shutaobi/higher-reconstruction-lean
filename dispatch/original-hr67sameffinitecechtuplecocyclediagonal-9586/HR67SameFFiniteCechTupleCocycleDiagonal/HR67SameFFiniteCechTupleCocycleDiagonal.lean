import HigherReconstruction.HR67SameFFiniteCechTupleORows
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-! On an unchanged nonempty support the original O-restriction is the identity.
Evaluating a literal degree-one cocycle on the constant triple therefore
kills the corresponding repeated pair, before any derived comparison. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open scoped BigOperators
universe u
variable {X : Scheme.{u}} [CompactSpace X] {R : CommRingCat.{u}}

theorem nativeSameFFiniteCechTupleImage_nonempty {n : ℕ}
    (v : Fin (n + 1) → Fin (nativeSameFFiniteAffineSize X)) :
    (Finset.univ.image v).Nonempty :=
  ⟨v 0, Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩⟩

theorem nativeSameFFiniteCechTupleORestriction_refl (f : X ⟶ Spec R)
    (s : Finset (Fin (nativeSameFFiniteAffineSize X))) (hs : s.Nonempty) (a : s ⊆ s)
    (x : NativeSameFFiniteCechOSections X s) :
    nativeSameFFiniteCechTupleORestriction f a x = x := by
  letI : ∀ t, Module R (NativeSameFFiniteCechOSections X t) :=
    nativeSameFSectionSlotModule f (nativeSameFFiniteAffineOpen X) (nativeStructureModule X)
  let D := nativeSameFCechSectionRestrictions f (nativeSameFFiniteAffineOpen X) (nativeStructureModule X)
  have hD : nativeSameFFiniteCechTupleORestriction f a x = D.restrict hs a x :=
    LinearMap.congr_fun (D.asStrict_restrict_of_nonempty hs a) x
  rw [hD]
  let U := nativeAtlasFiniteIntersection (nativeSameFFiniteAffineOpen X) s
  let T := nativeStructureModule X
  have ha : U ≤ U := nativeAtlasFiniteIntersection_subset (nativeSameFFiniteAffineOpen X) a
  change nativeSameFSectionsRestriction f U U ha T x = x
  have hi : (homOfLE ha).op = 𝟙 (op U) := Subsingleton.elim _ _
  calc
    nativeSameFSectionsRestriction f U U ha T x =
        T.val.map (homOfLE ha).op x :=
      nativeSameFSectionsRestriction_apply f U U ha T x
    _ = T.val.map (𝟙 (op U)) x :=
      congrArg (fun e : op U ⟶ op U => T.val.map e x) hi
    _ = x :=
      congrArg (fun g : T.val.presheaf.obj (op U) ⟶ T.val.presheaf.obj (op U) => g x)
        (T.val.presheaf.map_id (op U))

theorem nativeSameFFiniteCechTupleORestriction_eq_zero_iff (f : X ⟶ Spec R)
    {s t : Finset (Fin (nativeSameFFiniteAffineSize X))} (hs : s.Nonempty) (h : s = t) (a : s ⊆ t)
    (x : NativeSameFFiniteCechOSections X s) :
    nativeSameFFiniteCechTupleORestriction f a x = 0 ↔ x = 0 := by
  subst t
  rw [nativeSameFFiniteCechTupleORestriction_refl f s hs a x]

theorem nativeSameFFiniteCechTupleCocycle_constant (f : X ⟶ Spec R)
    (x : NativeSameFFiniteCechOTupleSlots X 1)
    (hx : ∀ v, nativeSameFFiniteCechTupleODelta f x v = 0)
    (i : Fin (nativeSameFFiniteAffineSize X)) :
    x (fun _ : Fin 2 => i) = 0 := by
  let w : Fin 2 → Fin (nativeSameFFiniteAffineSize X) := fun _ => i
  let v : Fin 3 → Fin (nativeSameFFiniteAffineSize X) := fun _ => i
  have e : Finset.univ.image w = Finset.univ.image v := by
    apply Finset.ext
    intro z
    constructor
    · intro hz
      obtain ⟨_, _, hs⟩ := Finset.mem_image.mp hz
      exact Finset.mem_image.mpr ⟨0, Finset.mem_univ _, hs⟩
    · intro hz
      obtain ⟨_, _, hs⟩ := Finset.mem_image.mp hz
      exact Finset.mem_image.mpr ⟨0, Finset.mem_univ _, hs⟩
  have a : Finset.univ.image w ⊆ Finset.univ.image v :=
    nativeSameFFiniteCechTupleOFace_subset (X := X) v (0 : Fin 3)
  let b := nativeSameFFiniteCechTupleORestriction f a (x w)
  have hv := hx v
  change (∑ j : Fin 3, (-1 : ℤ) ^ (j : ℕ) • b) = 0 at hv
  rw [Fin.sum_univ_three] at hv
  change (1 : ℤ) • b + (-1 : ℤ) • b + (1 : ℤ) • b = 0 at hv
  have hz : b = 0 := by
    simpa only [one_smul, neg_smul, add_neg_cancel, zero_add] using hv
  exact (nativeSameFFiniteCechTupleORestriction_eq_zero_iff f
    (nativeSameFFiniteCechTupleImage_nonempty (X := X) (n := 1) w) e a (x w)).mp hz

theorem nativeSameFFiniteCechTupleCocycle_repeated (f : X ⟶ Spec R)
    (x : NativeSameFFiniteCechOTupleSlots X 1)
    (hx : ∀ v, nativeSameFFiniteCechTupleODelta f x v = 0)
    (w : Fin 2 → Fin (nativeSameFFiniteAffineSize X)) (h : w 0 = w 1) :
    x w = 0 := by
  let i := w 0
  have hw : w = (fun _ : Fin 2 => i) := by
    funext j
    fin_cases j
    · rfl
    · exact h.symm
  exact Eq.mp (congrArg (fun t : Fin 2 → Fin (nativeSameFFiniteAffineSize X) => x t = 0) hw.symm)
    (nativeSameFFiniteCechTupleCocycle_constant f x hx i)

#print axioms nativeSameFFiniteCechTupleImage_nonempty
#print axioms nativeSameFFiniteCechTupleORestriction_refl
#print axioms nativeSameFFiniteCechTupleORestriction_eq_zero_iff
#print axioms nativeSameFFiniteCechTupleCocycle_constant
#print axioms nativeSameFFiniteCechTupleCocycle_repeated
end HigherReconstruction.D5ActualAffine
end
