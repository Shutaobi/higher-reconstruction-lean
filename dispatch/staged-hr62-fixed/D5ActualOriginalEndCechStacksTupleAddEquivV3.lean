import D5ActualOriginalCechStacksSectionOpenCast
import D5ActualOriginalCechStacksOrderedWindow
import D5ActualCechDependentIndexedAddEquiv

/-! Additive equivalence from the native finite-support Čech degree
to its literal Stacks increasing-tuple degree, on the same O-module
sheaf End(T). Every coefficient is on the actual original open. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue
universe u
variable (K : Type u) [Field K] [CharZero K]
variable (T : (literalSixChartScheme K).Modules)

abbrev NativeD5OriginalEndCechOrderedSlots (n : ℕ) : Type u :=
  ∀ t : StacksIncreasingIndex 6 n,
    chartSections (nativeD5OriginalCechTupleOpen K t) (nativeActualMeetEndModuleSheaf T)

private def nativeD5OriginalEndCechTuplePoint (n : ℕ) (s : Intersection 6 n) :
    chartSections (⊤ : (literalSixChartScheme K).Opens)
      (nativeD5OriginalCechCoefficientSheaf K (nativeActualMeetEndModuleSheaf T) s.val) ≃+
      chartSections (nativeD5OriginalCechTupleOpen K (nativeCechStacksOrderedIndex 6 n s))
        (nativeActualMeetEndModuleSheaf T) :=
  nativeActualCechOpenSectionAddCast (nativeActualMeetEndModuleSheaf T)
    (nativeD5OriginalCechTupleOpen_orderedWindow K s).symm

def nativeD5OriginalEndCechOrderedAddEquiv (n : ℕ) :
    NativeD5OriginalCechSectionSlots K (nativeActualMeetEndModuleSheaf T) ⊤ n ≃+
      NativeD5OriginalEndCechOrderedSlots K T n :=
  nativeActualCechIndexedAddEquiv (nativeCechStacksOrderedIndex 6 n)
    (nativeD5OriginalEndCechTuplePoint K T n)

theorem nativeD5OriginalEndCechOrderedAddEquiv_read (n : ℕ)
    (c : NativeD5OriginalCechSectionSlots K (nativeActualMeetEndModuleSheaf T) ⊤ n)
    (s : Intersection 6 n) :
    nativeD5OriginalEndCechOrderedAddEquiv K T n c (nativeCechStacksOrderedIndex 6 n s) =
      nativeActualCechOpenSectionAddCast (nativeActualMeetEndModuleSheaf T)
        (nativeD5OriginalCechTupleOpen_orderedWindow K s).symm (c s) := by
  rw [nativeD5OriginalEndCechOrderedAddEquiv, nativeActualCechIndexedAddEquiv_read,
    nativeD5OriginalEndCechTuplePoint]

#print axioms nativeD5OriginalEndCechOrderedAddEquiv
#print axioms nativeD5OriginalEndCechOrderedAddEquiv_read
end HigherReconstruction.D5ActualAffine
end
