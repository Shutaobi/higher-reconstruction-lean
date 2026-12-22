import HigherReconstruction.HR67SameFFiniteCechTupleOrderedRead
import HigherReconstruction.HR67SameFFiniteCechAlternatingDeltaZeroFull
import HigherReconstruction.HR67SameFFiniteCechAlternatingDeltaOneFull

/-! In degree zero a literal tuple is already increasing. Thus the old
ordered square-zero identity and the two checked extension squares give
the square-zero identity on every literal triple, without injectivity of
the triple. This is only the original finite section complex. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
universe u
variable {X : Scheme.{u}} [CompactSpace X] {R : CommRingCat.{u}}

theorem nativeSameFFiniteCechAlternatingTuple_orderedRead_zero
    (x : NativeSameFFiniteCechOTupleSlots X 0) :
    (fun v => nativeSameFFiniteCechAlternatingTuple (nativeSameFFiniteCechTupleOrderedRead x) v) =
      x := by
  funext v
  have h : ∀ i : Fin 1, i = 0 := by
    intro i
    apply Fin.ext
    have hi := i.isLt
    change i.val = 0
    omega
  let w : Fin 1 ↪o Fin (nativeSameFFiniteAffineSize X) :=
    { toFun := v
      inj' := fun i j _ => (h i).trans (h j).symm
      map_rel_iff' := by
        intro i j
        change v i ≤ v j ↔ i ≤ j
        simp only [h i, h j, le_refl] }
  change nativeSameFFiniteCechAlternatingTuple (nativeSameFFiniteCechTupleOrderedRead x)
      (fun j => w j) = x (fun j => w j)
  exact (nativeSameFFiniteCechAlternatingTuple_increasing
    (nativeSameFFiniteCechTupleOrderedRead x) w).trans
      (nativeSameFFiniteCechTupleOrderedRead_apply_sorted x w)

theorem nativeSameFFiniteCechTupleODelta_square_zero (f : X ⟶ Spec R)
    (x : NativeSameFFiniteCechOTupleSlots X 0)
    (v : Fin 3 → Fin (nativeSameFFiniteAffineSize X)) :
    nativeSameFFiniteCechTupleODelta f
      (fun w => nativeSameFFiniteCechTupleODelta f x w) v = 0 := by
  classical
  letI : ∀ s, Module R (NativeSameFFiniteCechOSections X s) :=
    nativeSameFSectionSlotModule f (nativeSameFFiniteAffineOpen X) (nativeStructureModule X)
  let D := (nativeSameFCechSectionRestrictions f (nativeSameFFiniteAffineOpen X)
    (nativeStructureModule X)).asStrict
  let y := nativeSameFFiniteCechTupleOrderedRead x
  have hy : (fun t => nativeSameFFiniteCechAlternatingTuple y t) = x :=
    nativeSameFFiniteCechAlternatingTuple_orderedRead_zero x
  have h₀ : (fun w => nativeSameFFiniteCechTupleODelta f x w) =
      (fun w => nativeSameFFiniteCechAlternatingTuple
        (nativeSameFFiniteCechOriginalODelta f 0 y) w) := by
    funext w
    exact (congrArg (fun z : NativeSameFFiniteCechOTupleSlots X 0 =>
      nativeSameFFiniteCechTupleODelta f z w) hy.symm).trans
        (nativeSameFFiniteCechAlternatingDeltaZero_full f y w).symm
  have h₁ : nativeSameFFiniteCechOriginalODelta f 1 (nativeSameFFiniteCechOriginalODelta f 0 y) =
      0 :=
    congrArg (fun g : Slots (NativeSameFFiniteCechOSections X) 0 →ₗ[R]
      Slots (NativeSameFFiniteCechOSections X) 2 => g y) (D.delta_square 0)
  rw [h₀, ← nativeSameFFiniteCechAlternatingDeltaOne_full f (nativeSameFFiniteCechOriginalODelta f 0 y) v, h₁]
  by_cases hv : Function.Injective v
  · rw [nativeSameFFiniteCechAlternatingTuple_of_injective _ v hv]
    simp only [nativeSameFFiniteCechAlternatingAt, Pi.zero_apply, smul_zero]
  · exact nativeSameFFiniteCechAlternatingTuple_of_repeat _ v hv

#print axioms nativeSameFFiniteCechAlternatingTuple_orderedRead_zero
#print axioms nativeSameFFiniteCechTupleODelta_square_zero
end HigherReconstruction.D5ActualAffine
end
