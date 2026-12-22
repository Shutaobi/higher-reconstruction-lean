import HigherReconstruction.HR67SameFFiniteCechAlternatingTupleFace
import HigherReconstruction.HR67SameFFiniteCechAlternatingDeltaOneInjective
import HigherReconstruction.HR67SameFFiniteCechAlternatingDeltaOneRepeat

/-! The ordered degree-one differential commutes with the actual
full-tuple alternating extension on the original cover. Injective and
repeated tuples use their separate original restriction calculations. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open scoped BigOperators
universe u
variable {X : Scheme.{u}} [CompactSpace X] {R : CommRingCat.{u}}

theorem nativeSameFFiniteCechAlternatingDeltaOne_full (f : X ⟶ Spec R)
    (x : Slots (NativeSameFFiniteCechOSections X) 1)
    (v : Fin 3 → Fin (nativeSameFFiniteAffineSize X)) :
    nativeSameFFiniteCechAlternatingTuple (nativeSameFFiniteCechOriginalODelta f 1 x) v =
      nativeSameFFiniteCechTupleODelta f (fun w => nativeSameFFiniteCechAlternatingTuple x w) v := by
  by_cases hv : Function.Injective v
  · let s := nativeSameFFiniteCechInjectiveTupleIndex X 2 v hv
    let t := nativeSameFFiniteCechInjectiveTupleEnumeration X 2 v hv
    let y : NativeSameFFiniteCechOTupleSlots X 1 := fun w =>
      nativeSameFFiniteCechAlternatingTuple x w
    calc
      nativeSameFFiniteCechAlternatingTuple (nativeSameFFiniteCechOriginalODelta f 1 x) v =
          nativeSameFFiniteCechAlternatingAt (nativeSameFFiniteCechOriginalODelta f 1 x) s t :=
        nativeSameFFiniteCechAlternatingTuple_of_injective _ v hv
      _ = ∑ j : Fin 3, (-1 : ℤ) ^ (j : ℕ) •
          nativeSameFFiniteCechOriginalOFaceRestriction f s (t j)
            (nativeSameFFiniteCechAlternatingAt x (face s (t j))
              (nativeSameFFiniteCechEnumeratedFace (X := X) s t j)) :=
        nativeSameFFiniteCechAlternatingDeltaOneInjective f x s t
      _ = nativeSameFFiniteCechTupleODelta f y v := by
        unfold nativeSameFFiniteCechTupleODelta
        apply Finset.sum_congr rfl
        intro j _
        exact congrArg (fun w : NativeSameFFiniteCechOSections X (Finset.univ.image v) =>
          (-1 : ℤ) ^ (j : ℕ) • w) (nativeSameFFiniteCechAlternatingTuple_read_face f x v hv j).symm
  · exact nativeSameFFiniteCechAlternatingDeltaOne_repeat f x v hv

#print axioms nativeSameFFiniteCechAlternatingDeltaOne_full
end HigherReconstruction.D5ActualAffine
end
