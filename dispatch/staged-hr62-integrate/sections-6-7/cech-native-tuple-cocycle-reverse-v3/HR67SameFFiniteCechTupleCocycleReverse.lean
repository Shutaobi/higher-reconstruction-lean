import HigherReconstruction.HR67SameFFiniteCechTupleCocycleDiagonal

/-! On an outside-repeated triple of the same original cover, a literal
1-cocycle identifies the two oriented pair values with opposite signs.
The equality lives on the actual forward pair's support and uses exactly
the original restriction to identify the equal supports. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open scoped BigOperators
universe u
variable {X : Scheme.{u}} [CompactSpace X] {R : CommRingCat.{u}}

theorem nativeSameFFiniteCechTupleOutsideFaceZero_support
    (v : Fin 3 → Fin (nativeSameFFiniteAffineSize X)) (h : v 0 = v 2) :
    Finset.univ.image (nativeSameFFiniteCechTupleOFace v 0) = Finset.univ.image v := by
  apply le_antisymm
  · exact nativeSameFFiniteCechTupleOFace_subset v 0
  · intro z hz
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hz
    fin_cases j
    · refine Finset.mem_image.mpr ⟨1, Finset.mem_univ _, ?_⟩
      change v 2 = z
      exact h.symm.trans hj
    · exact Finset.mem_image.mpr ⟨0, Finset.mem_univ _, hj⟩
    · exact Finset.mem_image.mpr ⟨1, Finset.mem_univ _, hj⟩

theorem nativeSameFFiniteCechTupleOutsideFaceTwo_support
    (v : Fin 3 → Fin (nativeSameFFiniteAffineSize X)) (h : v 0 = v 2) :
    Finset.univ.image (nativeSameFFiniteCechTupleOFace v 2) = Finset.univ.image v := by
  apply le_antisymm
  · exact nativeSameFFiniteCechTupleOFace_subset v 2
  · intro z hz
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hz
    fin_cases j
    · exact Finset.mem_image.mpr ⟨0, Finset.mem_univ _, hj⟩
    · exact Finset.mem_image.mpr ⟨1, Finset.mem_univ _, hj⟩
    · refine Finset.mem_image.mpr ⟨0, Finset.mem_univ _, ?_⟩
      change v 0 = z
      exact h.trans hj

theorem nativeSameFFiniteCechTupleOutsideReverse_subset
    (v : Fin 3 → Fin (nativeSameFFiniteAffineSize X)) (h : v 0 = v 2) :
    Finset.univ.image (nativeSameFFiniteCechTupleOFace v 0) ⊆
      Finset.univ.image (nativeSameFFiniteCechTupleOFace v 2) :=
  le_of_eq ((nativeSameFFiniteCechTupleOutsideFaceZero_support v h).trans
    (nativeSameFFiniteCechTupleOutsideFaceTwo_support v h).symm)

private theorem nativeSameFFiniteCechTupleORestriction_injective_of_eq (f : X ⟶ Spec R)
    {s t : Finset (Fin (nativeSameFFiniteAffineSize X))} (hs : s.Nonempty) (h : s = t) (a : s ⊆ t) :
    Function.Injective (nativeSameFFiniteCechTupleORestriction f a) := by
  subst t
  intro z w hw
  rw [nativeSameFFiniteCechTupleORestriction_refl f s hs a z,
    nativeSameFFiniteCechTupleORestriction_refl f s hs a w] at hw
  exact hw

theorem nativeSameFFiniteCechTupleCocycle_reverse (f : X ⟶ Spec R)
    (x : NativeSameFFiniteCechOTupleSlots X 1)
    (hx : ∀ v, nativeSameFFiniteCechTupleODelta f x v = 0)
    (v : Fin 3 → Fin (nativeSameFFiniteAffineSize X)) (h : v 0 = v 2) :
    nativeSameFFiniteCechTupleORestriction f (nativeSameFFiniteCechTupleOutsideReverse_subset v h)
      (x (nativeSameFFiniteCechTupleOFace v 0)) = -x (nativeSameFFiniteCechTupleOFace v 2) := by
  letI : ∀ s, Module R (NativeSameFFiniteCechOSections X s) :=
    nativeSameFSectionSlotModule f (nativeSameFFiniteAffineOpen X) (nativeStructureModule X)
  let D := (nativeSameFCechSectionRestrictions f (nativeSameFFiniteAffineOpen X)
    (nativeStructureModule X)).asStrict
  let b : Fin 3 → NativeSameFFiniteCechOSections X (Finset.univ.image v) :=
    nativeSameFFiniteCechTupleOFaceValue f x v
  have hm : (nativeSameFFiniteCechTupleOFace v 1) 0 =
      (nativeSameFFiniteCechTupleOFace v 1) 1 := h
  have hz : b 1 = 0 := nativeSameFFiniteCechTupleOFaceValue_zero f x v 1
    (nativeSameFFiniteCechTupleCocycle_repeated f x hx _ hm)
  have hv := hx v
  change (∑ j : Fin 3, (-1 : ℤ) ^ (j : ℕ) • b j) = 0 at hv
  rw [Fin.sum_univ_three] at hv
  change (1 : ℤ) • b 0 + (-1 : ℤ) • b 1 + (1 : ℤ) • b 2 = 0 at hv
  have hsum : b 0 + b 2 = 0 := by
    simpa only [hz, one_smul, neg_smul, neg_zero, add_zero] using hv
  have hneg : b 0 = -b 2 := by
    calc
      b 0 = (b 0 + b 2) + (-b 2) := by rw [add_assoc, add_neg_cancel, add_zero]
      _ = -b 2 := by rw [hsum, zero_add]
  let a := nativeSameFFiniteCechTupleOutsideReverse_subset v h
  let a₂ := nativeSameFFiniteCechTupleOFace_subset v (2 : Fin 3)
  apply nativeSameFFiniteCechTupleORestriction_injective_of_eq f
    (nativeSameFFiniteCechTupleImage_nonempty (X := X) (n := 1)
      (nativeSameFFiniteCechTupleOFace v 2))
    (nativeSameFFiniteCechTupleOutsideFaceTwo_support v h) a₂
  let r₂ := D.restrict a₂
  change r₂ (nativeSameFFiniteCechTupleORestriction f a (x (nativeSameFFiniteCechTupleOFace v 0))) =
    r₂ (-x (nativeSameFFiniteCechTupleOFace v 2))
  calc
    _ = b 0 := D.trans a a₂ (x (nativeSameFFiniteCechTupleOFace v 0))
    _ = -b 2 := hneg
    _ = _ := (map_neg r₂ (x (nativeSameFFiniteCechTupleOFace v 2))).symm

#print axioms nativeSameFFiniteCechTupleOutsideFaceZero_support
#print axioms nativeSameFFiniteCechTupleOutsideFaceTwo_support
#print axioms nativeSameFFiniteCechTupleOutsideReverse_subset
#print axioms nativeSameFFiniteCechTupleCocycle_reverse
end HigherReconstruction.D5ActualAffine
end
