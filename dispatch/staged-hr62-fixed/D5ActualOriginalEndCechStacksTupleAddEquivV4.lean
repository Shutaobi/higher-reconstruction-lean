import D5ActualOriginalEndCechStacksTupleCore

/-! The actual additive ordered-cochain equivalence reads the original
section at the corresponding tuple, with no different open. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue
universe u
variable (K : Type u) [Field K] [CharZero K]
variable (T : (literalSixChartScheme K).Modules)

theorem nativeD5OriginalEndCechOrderedAddEquiv_read (n : ℕ)
    (c : NativeD5OriginalCechSectionSlots K (nativeActualMeetEndModuleSheaf T) ⊤ n)
    (s : Intersection 6 n) :
    nativeD5OriginalEndCechOrderedAddEquiv K T n c (nativeCechStacksOrderedIndex 6 n s) =
      nativeActualCechOpenSectionAddCast (nativeActualMeetEndModuleSheaf T)
        (nativeD5OriginalCechTupleOpen_orderedWindow K s).symm (c s) := by
  rw [nativeD5OriginalEndCechOrderedAddEquiv, nativeActualCechIndexedAddEquiv_read,
    nativeD5OriginalEndCechTuplePoint]
  rfl

#print axioms nativeD5OriginalEndCechOrderedAddEquiv_read
end HigherReconstruction.D5ActualAffine
end
