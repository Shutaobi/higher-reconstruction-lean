import HigherReconstruction.HR67SameFFiniteCechTupleCocycleReverse
import HigherReconstruction.HR67SameFFiniteCechAlternatingTupleLinear
import HigherReconstruction.HR67SameFFiniteCechTupleDeltaLinear
import HigherReconstruction.HR67SameFFiniteCechTupleOrderedChainRead
import HigherReconstruction.HR67SameFFiniteCechAlternatingDeltaOneFull

/-! A full literal 1-cocycle of the original cover is the alternating
extension of its increasing read. This applies to cycles, not to
arbitrary full cochains. In the descending case both cycles are read
on the same outside-repeated triple and the same two oriented faces. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
universe u
variable {X : Scheme.{u}} [CompactSpace X] {R : CommRingCat.{u}}

private def hr67SameFCechIncreasingPair (v : Fin 2 → Fin (nativeSameFFiniteAffineSize X))
    (h : v 0 < v 1) : Fin 2 ↪o Fin (nativeSameFFiniteAffineSize X) where
  toFun := v
  inj' := by
    intro i j he
    fin_cases i <;> fin_cases j
    · rfl
    · exact ((ne_of_lt h) he).elim
    · exact ((ne_of_lt h) he.symm).elim
    · rfl
  map_rel_iff' := by
    intro i j
    fin_cases i <;> fin_cases j
    · exact ⟨fun _ => le_rfl, fun _ => le_rfl⟩
    · exact ⟨fun _ => by decide, fun _ => le_of_lt h⟩
    · exact ⟨fun hv => (not_le_of_gt h hv).elim,
        fun hz => ((by decide : ¬ (1 : Fin 2) ≤ 0) hz).elim⟩
    · exact ⟨fun _ => le_rfl, fun _ => le_rfl⟩

private theorem hr67SameFCechReadExtend_increasing (x : NativeSameFFiniteCechOTupleSlots X 1)
    (v : Fin 2 → Fin (nativeSameFFiniteAffineSize X)) (h : v 0 < v 1) :
    nativeSameFFiniteCechAlternatingTuple (nativeSameFFiniteCechTupleOrderedRead x) v = x v := by
  let w := hr67SameFCechIncreasingPair v h
  change nativeSameFFiniteCechAlternatingTuple (nativeSameFFiniteCechTupleOrderedRead x)
      (fun j => w j) = x (fun j => w j)
  exact (nativeSameFFiniteCechAlternatingTuple_increasing
    (nativeSameFFiniteCechTupleOrderedRead x) w).trans
      (nativeSameFFiniteCechTupleOrderedRead_apply_sorted x w)

theorem nativeSameFFiniteCechTupleCocycle_extend_read (f : X ⟶ Spec R)
    (x : NativeSameFFiniteCechOTupleSlots X 1)
    (hx : ∀ v, nativeSameFFiniteCechTupleODelta f x v = 0) :
    (fun v => nativeSameFFiniteCechAlternatingTuple (nativeSameFFiniteCechTupleOrderedRead x) v) =
      x := by
  letI : ∀ s, Module R (NativeSameFFiniteCechOSections X s) :=
    nativeSameFSectionSlotModule f (nativeSameFFiniteAffineOpen X) (nativeStructureModule X)
  let D := (nativeSameFCechSectionRestrictions f (nativeSameFFiniteAffineOpen X)
    (nativeStructureModule X)).asStrict
  let y : NativeSameFFiniteCechOTupleSlots X 1 := fun v =>
    nativeSameFFiniteCechAlternatingTuple (nativeSameFFiniteCechTupleOrderedRead x) v
  have hy : ∀ t, nativeSameFFiniteCechTupleODelta f y t = 0 := by
    have hx' : (fun v => nativeSameFFiniteCechTupleODelta f x v) =
        (0 : NativeSameFFiniteCechOTupleSlots X 2) := funext hx
    have hd : nativeSameFFiniteCechOriginalODelta f 1 (nativeSameFFiniteCechTupleOrderedRead x) =
        0 := by
      rw [← nativeSameFFiniteCechTupleOrderedRead_delta f 1 x, hx']
      exact map_zero (nativeSameFFiniteCechTupleOrderedReadLinear f 2)
    intro t
    change nativeSameFFiniteCechTupleODelta f
      (fun w => nativeSameFFiniteCechAlternatingTuple (nativeSameFFiniteCechTupleOrderedRead x) w) t = 0
    rw [← nativeSameFFiniteCechAlternatingDeltaOne_full f (nativeSameFFiniteCechTupleOrderedRead x) t,
      hd]
    exact congrArg (fun z : NativeSameFFiniteCechOTupleSlots X 2 => z t)
      (map_zero (nativeSameFFiniteCechAlternatingTupleLinear f 2))
  funext v
  change y v = x v
  rcases lt_trichotomy (v 0) (v 1) with h | h | h
  · exact hr67SameFCechReadExtend_increasing x v h
  · have hn : ¬ Function.Injective v := fun H => (by decide : (0 : Fin 2) ≠ 1) (H h)
    exact (nativeSameFFiniteCechAlternatingTuple_of_repeat _ v hn).trans
      (nativeSameFFiniteCechTupleCocycle_repeated f x hx v h).symm
  · let t : Fin 3 → Fin (nativeSameFFiniteAffineSize X) :=
      fun j => if j = 1 then v 0 else v 1
    have ht : t 0 = t 2 := rfl
    let w₀ := nativeSameFFiniteCechTupleOFace t (0 : Fin 3)
    let w₂ := nativeSameFFiniteCechTupleOFace t (2 : Fin 3)
    have hw₀ : w₀ = v := by
      funext i
      fin_cases i
      · rfl
      · rfl
    have hw₂ : w₂ 0 < w₂ 1 := h
    have hv₂ : y w₂ = x w₂ := hr67SameFCechReadExtend_increasing x w₂ hw₂
    let a := nativeSameFFiniteCechTupleOutsideReverse_subset t ht
    have hs : Finset.univ.image w₀ = Finset.univ.image w₂ :=
      (nativeSameFFiniteCechTupleOutsideFaceZero_support t ht).trans
        (nativeSameFFiniteCechTupleOutsideFaceTwo_support t ht).symm
    have hrest : nativeSameFFiniteCechTupleORestriction f a (y w₀) =
        nativeSameFFiniteCechTupleORestriction f a (x w₀) :=
      (nativeSameFFiniteCechTupleCocycle_reverse f y hy t ht).trans
        ((congrArg (fun z : NativeSameFFiniteCechOSections X (Finset.univ.image w₂) => -z) hv₂).trans
          (nativeSameFFiniteCechTupleCocycle_reverse f x hx t ht).symm)
    let b := D.restrict a
    have hb : nativeSameFFiniteCechTupleORestriction f a (y w₀ - x w₀) = 0 := by
      change b (y w₀ - x w₀) = 0
      rw [map_sub]
      change nativeSameFFiniteCechTupleORestriction f a (y w₀) -
        nativeSameFFiniteCechTupleORestriction f a (x w₀) = 0
      rw [hrest, sub_self]
    have hw : y w₀ = x w₀ := sub_eq_zero.mp
      ((nativeSameFFiniteCechTupleORestriction_eq_zero_iff f
        (nativeSameFFiniteCechTupleImage_nonempty (X := X) (n := 1) w₀) hs a (y w₀ - x w₀)).mp hb)
    exact Eq.mp (congrArg (fun w : Fin 2 → Fin (nativeSameFFiniteAffineSize X) => y w = x w) hw₀) hw

theorem nativeSameFFiniteCechTupleCocycle_extend_read_ker (f : X ⟶ Spec R) :
    letI : ∀ s, Module R (NativeSameFFiniteCechOSections X s) :=
      nativeSameFSectionSlotModule f (nativeSameFFiniteAffineOpen X) (nativeStructureModule X)
    ∀ x : LinearMap.ker (nativeSameFFiniteCechTupleODeltaLinear f 1),
      nativeSameFFiniteCechAlternatingTupleLinear f 1 (nativeSameFFiniteCechTupleOrderedReadLinear f 1 x.val) =
        x.val := by
  letI : ∀ s, Module R (NativeSameFFiniteCechOSections X s) :=
    nativeSameFSectionSlotModule f (nativeSameFFiniteAffineOpen X) (nativeStructureModule X)
  intro x
  exact nativeSameFFiniteCechTupleCocycle_extend_read f x.val
    (fun v => congrFun (LinearMap.mem_ker.mp x.property) v)

#print axioms nativeSameFFiniteCechTupleCocycle_extend_read
#print axioms nativeSameFFiniteCechTupleCocycle_extend_read_ker
end HigherReconstruction.D5ActualAffine
end
