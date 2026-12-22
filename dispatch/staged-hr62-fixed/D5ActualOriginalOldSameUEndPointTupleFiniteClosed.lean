import D5ActualOriginalCechAllTupleModuleFiniteFaces
import D5ActualOriginalOldSameUEndPointTuplePrimitive
import D5ActualOriginalEndCechStacksAllTupleProjection
import D5ActualOriginalEndCechStacksTupleDifferential

/-! The same finite projection of a closed all-tuple End cocycle is
closed in the original top finite-support row. This supplies the
closedness input of the existing old reflected self-extension; it
does not use a point-product presentation, a split or cohomology. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue HROriginalKMIndependentOldRawAtlas
universe u
variable (K : Type u) [Field K] [CharZero K] (U : (independentOldRawScheme K).Modules)

private theorem nativeActualCechFiniteTupleCast_cancel {X : Scheme.{u}} (E : X.Modules)
    {V W : X.Opens} (h : V = W) (x : chartSections V E) :
    nativeActualCechOpenSectionAddCast E h.symm (nativeActualCechOpenSectionAddCast E h x) = x := by
  subst W
  rfl

theorem nativeD5OriginalOldSameUEnd_pointTupleFiniteProjection_compare
    (n : ℕ) (c : NativeD5OriginalEndCechAllTupleSlots K (nativeD5OriginalOldSameUPointBundle K U) n) :
    nativeD5OriginalEndCechOrderedAddEquiv K (nativeD5OriginalOldSameUPointBundle K U) n
        (nativeD5OriginalCechAllTupleModuleToFiniteSlots K (nativeD5OriginalOldSameUPointEnd K U) n c) =
      nativeD5OriginalEndCechAllTupleProjection K (nativeD5OriginalOldSameUPointBundle K U) n c := by
  let T := nativeD5OriginalOldSameUPointBundle K U
  let E := nativeD5OriginalOldSameUPointEnd K U
  let a := nativeD5OriginalCechAllTupleModuleToFiniteSlots K E n c
  change nativeD5OriginalEndCechOrderedAddEquiv K T n a = nativeD5OriginalEndCechAllTupleProjection K T n c
  funext t
  obtain ⟨s, rfl⟩ := (nativeCechStacksOrderedIndex 6 n).surjective t
  rw [nativeD5OriginalEndCechOrderedAddEquiv_read K T n a s]
  exact nativeActualCechFiniteTupleCast_cancel E (nativeD5OriginalCechTupleOpen_orderedWindow K s)
    (c (nativeCechStacksOrderedIndex 6 n s))

theorem nativeD5OriginalOldSameUEnd_pointTupleFiniteProjection_closed
    (c : NativeD5OriginalEndCechAllTupleSlots K (nativeD5OriginalOldSameUPointBundle K U) 1)
    (hc : nativeD5OriginalEndCechAllTupleDifferential K (nativeD5OriginalOldSameUPointBundle K U) 1 c = 0) :
    nativeD5OriginalEndSheafTopDifferential K (nativeD5OriginalOldSameUPointBundle K U) 1
        (nativeD5OriginalCechAllTupleModuleToFiniteSlots K (nativeD5OriginalOldSameUPointEnd K U) 1 c) = 0 := by
  let T := nativeD5OriginalOldSameUPointBundle K U
  let E := nativeD5OriginalOldSameUPointEnd K U
  let a := nativeD5OriginalCechAllTupleModuleToFiniteSlots K E 1 c
  let e := nativeD5OriginalEndCechOrderedAddEquiv K T 2
  have hc' : nativeD5OriginalEndCechAllTupleDifferential K T 1 c = 0 := hc
  change nativeD5OriginalEndSheafTopDifferential K T 1 a = 0
  apply e.injective
  calc
    _ = nativeD5OriginalEndCechOrderedDifferential K T 1
        (nativeD5OriginalEndCechOrderedAddEquiv K T 1 a) :=
      nativeD5OriginalEndCechOrderedDifferential_compare K T 1 a
    _ = nativeD5OriginalEndCechOrderedDifferential K T 1
        (nativeD5OriginalEndCechAllTupleProjection K T 1 c) :=
      congrArg (fun b : NativeD5OriginalEndCechOrderedSlots K T 1 =>
        nativeD5OriginalEndCechOrderedDifferential K T 1 b)
        (nativeD5OriginalOldSameUEnd_pointTupleFiniteProjection_compare K U 1 c)
    _ = nativeD5OriginalEndCechAllTupleProjection K T 2
        (nativeD5OriginalEndCechAllTupleDifferential K T 1 c) :=
      (nativeD5OriginalEndCechAllTupleProjection_commutes K T 1 c).symm
    _ = 0 := by rw [hc', map_zero]
    _ = _ := e.map_zero.symm

#print axioms nativeD5OriginalOldSameUEnd_pointTupleFiniteProjection_compare
#print axioms nativeD5OriginalOldSameUEnd_pointTupleFiniteProjection_closed
end HigherReconstruction.D5ActualAffine
end
