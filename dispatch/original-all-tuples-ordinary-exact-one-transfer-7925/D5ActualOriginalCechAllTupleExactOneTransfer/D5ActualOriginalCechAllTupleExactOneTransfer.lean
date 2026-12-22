import D5ActualOriginalCechAllTupleSingletonInverse
import D5ActualOriginalCechAllTupleSquareZero
import D5ActualOriginalCechClosedOneProjectionUnique

/-! A true closed all-tuple 1-cochain whose increasing projection is
a boundary is the boundary of the literal singleton lift. The two
closed inputs are equal by their evaluated original pair coordinates.
This is native degree-one exactness transfer, not a comparison to
derived global sections. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue
universe u
variable (K : Type u) [Field K] [CharZero K]
variable (T : (literalSixChartScheme K).Modules)

theorem nativeD5OriginalEndCechAllTupleOneBoundary_of_ordered
    (c : NativeD5OriginalEndCechAllTupleSlots K T 1)
    (hc : nativeD5OriginalEndCechAllTupleDifferential K T 1 c = 0)
    (b : NativeD5OriginalEndCechOrderedSlots K T 0)
    (hb : nativeD5OriginalEndCechOrderedDifferential K T 0 b =
      nativeD5OriginalEndCechAllTupleProjection K T 1 c) :
    nativeD5OriginalEndCechAllTupleDifferential K T 0
        (nativeD5OriginalEndCechAllTupleExtendZero K T b) = c := by
  let a := nativeD5OriginalEndCechAllTupleExtendZero K T b
  apply nativeD5OriginalEndCechAllTupleProjection_closedOne_unique K T _ _
    (nativeD5OriginalEndCechAllTupleDifferential_square_zero K T a) hc
  calc
    _ = nativeD5OriginalEndCechOrderedDifferential K T 0
        (nativeD5OriginalEndCechAllTupleProjection K T 0 a) :=
      nativeD5OriginalEndCechAllTupleProjection_commutes K T 0 a
    _ = nativeD5OriginalEndCechOrderedDifferential K T 0 b :=
      congrArg (nativeD5OriginalEndCechOrderedDifferential K T 0)
        (nativeD5OriginalEndCechAllTupleProjection_extendZero K T b)
    _ = _ := hb

theorem nativeD5OriginalEndCechAllTupleExactOne_of_ordered
    (ordered : Function.Exact
      (nativeD5OriginalEndCechOrderedDifferential K T 0)
      (nativeD5OriginalEndCechOrderedDifferential K T 1)) :
    Function.Exact (nativeD5OriginalEndCechAllTupleDifferential K T 0)
      (nativeD5OriginalEndCechAllTupleDifferential K T 1) := by
  intro c
  constructor
  · intro hc
    have hp : nativeD5OriginalEndCechOrderedDifferential K T 1
        (nativeD5OriginalEndCechAllTupleProjection K T 1 c) = 0 := by
      rw [← nativeD5OriginalEndCechAllTupleProjection_commutes K T 1 c, hc, map_zero]
    obtain ⟨b,hb⟩ := (ordered _).mp hp
    exact ⟨nativeD5OriginalEndCechAllTupleExtendZero K T b,
      nativeD5OriginalEndCechAllTupleOneBoundary_of_ordered K T c hc b hb⟩
  · rintro ⟨a,rfl⟩
    exact nativeD5OriginalEndCechAllTupleDifferential_square_zero K T a

#print axioms nativeD5OriginalEndCechAllTupleOneBoundary_of_ordered
#print axioms nativeD5OriginalEndCechAllTupleExactOne_of_ordered
end HigherReconstruction.D5ActualAffine
end
