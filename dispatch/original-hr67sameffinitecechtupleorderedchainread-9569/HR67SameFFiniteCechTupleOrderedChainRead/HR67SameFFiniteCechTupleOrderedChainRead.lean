import HigherReconstruction.HR67SameFFiniteCechTupleOrderedRead
import HigherReconstruction.HR67SameFFiniteCechOrderedDifferential

/-! The increasing-tuple restriction is a cochain map on the literal
old section restrictions. Each sorted face is the pushforward of the
same succAbove omission, so no replacement cover or coefficient map
appears. This is a retraction, not a homotopy comparison. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open scoped BigOperators
universe u
variable {X : Scheme.{u}} [CompactSpace X] {R : CommRingCat.{u}}

private theorem nativeSameFCechSortedReadRestriction_congr (f : X ⟶ Spec R) {n : ℕ}
    (x : NativeSameFFiniteCechOTupleSlots X n)
    {s t : Intersection (nativeSameFFiniteAffineSize X) n}
    {z : Finset (Fin (nativeSameFFiniteAffineSize X))}
    (h : s = t) (a : s.val ⊆ z) (b : t.val ⊆ z) :
    nativeSameFFiniteCechTupleORestriction f a (nativeSameFFiniteCechTupleOrderedRead x s) =
      nativeSameFFiniteCechTupleORestriction f b (nativeSameFFiniteCechTupleOrderedRead x t) := by
  subst t
  rfl

theorem nativeSameFFiniteCechTupleOrderedRead_delta (f : X ⟶ Spec R) (n : ℕ)
    (x : NativeSameFFiniteCechOTupleSlots X n) :
    nativeSameFFiniteCechTupleOrderedRead (X := X) (n := n + 1)
        (fun v => nativeSameFFiniteCechTupleODelta f x v) =
      nativeSameFFiniteCechOriginalODelta f n (nativeSameFFiniteCechTupleOrderedRead x) := by
  funext s
  obtain ⟨v, rfl⟩ := (nativeSameFFiniteCechOrderedIndexEquiv X (n + 1)).surjective s
  let s := (nativeSameFFiniteCechOrderedIndexEquiv X (n + 1)) v
  let y := nativeSameFFiniteCechTupleOrderedRead x
  change nativeSameFFiniteCechTupleOrderedRead (X := X) (n := n + 1)
      (fun w => nativeSameFFiniteCechTupleODelta f x w) s =
    nativeSameFFiniteCechOriginalODelta f n y s
  rw [nativeSameFFiniteCechTupleOrderedRead_apply_sorted, nativeSameFFiniteCechOriginalODelta_ordered]
  unfold nativeSameFFiniteCechTupleODelta
  apply Finset.sum_congr rfl
  intro j _
  apply congrArg (fun z : NativeSameFFiniteCechOSections X s.val => (-1 : ℤ) ^ (j : ℕ) • z)
  let l := nativeSameFFiniteCechOrderedFace X n v j
  let w := (Fin.succAboveOrderEmb j).trans v
  let t := (nativeSameFFiniteCechOrderedIndexEquiv X n) w
  have hi : s.val.orderIsoOfFin s.property j = l := by
    apply Subtype.ext
    change ((nativeSameFFiniteCechOrderedIndexEquiv X (n + 1)).symm s) j = v j
    exact congrArg (fun g : Fin (n + 2) ↪o Fin (nativeSameFFiniteAffineSize X) => g j)
      ((nativeSameFFiniteCechOrderedIndexEquiv X (n + 1)).left_inv v)
  have hd : face s l = t := nativeSameFFiniteCechOrderedIndex_face X n v j
  have a : t.val ⊆ s.val := nativeSameFFiniteCechTupleOFace_subset (X := X) (fun i => v i) j
  calc
    nativeSameFFiniteCechTupleOFaceValue f x (fun i => v i) j =
        nativeSameFFiniteCechTupleORestriction f a (y t) :=
      congrArg (nativeSameFFiniteCechTupleORestriction f a)
        (nativeSameFFiniteCechTupleOrderedRead_apply_sorted x w).symm
    _ = nativeSameFFiniteCechOriginalOFaceRestriction f s l (y (face s l)) :=
      (nativeSameFCechSortedReadRestriction_congr f x hd (Finset.erase_subset l.val s.val) a).symm
    _ = _ := congrArg (fun q : Face s.val =>
      nativeSameFFiniteCechOriginalOFaceRestriction f s q (y (face s q))) hi.symm

#print axioms nativeSameFFiniteCechTupleOrderedRead_delta
end HigherReconstruction.D5ActualAffine
end
