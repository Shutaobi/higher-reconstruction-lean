import HigherReconstruction.HR67SameFFiniteCechEnumeratedFace
import HigherReconstruction.HR67SameFFiniteCechAlternatingTupleRestrictionPermute

/-! Compare the actual full-tuple face of an injective tuple with the
erased face of the same support enumeration. The two old O restrictions
are the same restriction on the same inclusion of finite supports. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
universe u
variable {X : Scheme.{u}} [CompactSpace X] {R : CommRingCat.{u}} {n : ℕ}

theorem nativeSameFFiniteCechAlternatingTuple_read_face (f : X ⟶ Spec R)
    (x : Slots (NativeSameFFiniteCechOSections X) n)
    (v : Fin (n + 2) → Fin (nativeSameFFiniteAffineSize X)) (hv : Function.Injective v)
    (j : Fin (n + 2)) :
    let s := nativeSameFFiniteCechInjectiveTupleIndex X (n + 1) v hv
    let t := nativeSameFFiniteCechInjectiveTupleEnumeration X (n + 1) v hv
    nativeSameFFiniteCechTupleOFaceValue f (fun w => nativeSameFFiniteCechAlternatingTuple x w) v j =
      nativeSameFFiniteCechOriginalOFaceRestriction f s (t j)
        (nativeSameFFiniteCechAlternatingAt x (face s (t j))
          (nativeSameFFiniteCechEnumeratedFace (X := X) s t j)) := by
  let s := nativeSameFFiniteCechInjectiveTupleIndex X (n + 1) v hv
  let t := nativeSameFFiniteCechInjectiveTupleEnumeration X (n + 1) v hv
  let d := face s (t j)
  let e := nativeSameFFiniteCechEnumeratedFace (X := X) s t j
  let y : NativeSameFFiniteCechOTupleSlots X n := fun w =>
    nativeSameFFiniteCechAlternatingTuple x w
  have h : nativeSameFFiniteCechTupleOFace v j = (fun i => (e i).val) := by
    funext i
    exact (nativeSameFFiniteCechEnumeratedFace_apply (X := X) s t j i).symm
  have a : Finset.univ.image (fun i => (e i).val) ⊆ Finset.univ.image v := by
    rw [← h]
    exact nativeSameFFiniteCechTupleOFace_subset v j
  have a' : d.val ⊆ Finset.univ.image v := Finset.erase_subset (t j).val s.val
  have hread : nativeSameFFiniteCechTupleOFaceValue f y v j =
      nativeSameFFiniteCechTupleORead f y v (fun i => (e i).val) a :=
    nativeSameFFiniteCechTupleORead_congr f y v (nativeSameFFiniteCechTupleOFace_subset v j) a h
  exact hread.trans (nativeSameFFiniteCechAlternatingTuple_read_enumeration f x v d e a a')

#print axioms nativeSameFFiniteCechAlternatingTuple_read_face
end HigherReconstruction.D5ActualAffine
end
