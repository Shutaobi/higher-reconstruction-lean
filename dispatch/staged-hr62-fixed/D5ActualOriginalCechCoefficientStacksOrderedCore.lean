import D5ActualOriginalCechStacksSectionOpenCast
import D5ActualOriginalCechStacksOrderedWindow
import D5ActualCechDependentIndexedAddEquiv

/-! An actual coefficient sheaf, in particular the genuine finite
evaluation kernel on this original scheme, uses the same ordered
Fin6 support-to-tuple equivalence. No End(T) assumption is made. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue
universe u
variable (K : Type u) [Field K] [CharZero K]
variable (E : (literalSixChartScheme K).Modules)

abbrev NativeD5OriginalCechCoefficientOrderedSlots (n : ℕ) : Type u :=
  ∀ t : StacksIncreasingIndex 6 n, chartSections (nativeD5OriginalCechTupleOpen K t) E

def nativeD5OriginalCechCoefficientOrderedTuplePoint (n : ℕ) (s : Intersection 6 n) :
    chartSections (⊤ : (literalSixChartScheme K).Opens)
      (nativeD5OriginalCechCoefficientSheaf K E s.val) ≃+
      chartSections (nativeD5OriginalCechTupleOpen K (nativeCechStacksOrderedIndex 6 n s)) E :=
  nativeActualCechOpenSectionAddCast E (nativeD5OriginalCechTupleOpen_orderedWindow K s).symm

def nativeD5OriginalCechCoefficientOrderedAddEquiv (n : ℕ) :
    NativeD5OriginalCechSectionSlots K E ⊤ n ≃+
      NativeD5OriginalCechCoefficientOrderedSlots K E n :=
  nativeActualCechIndexedAddEquiv (nativeCechStacksOrderedIndex 6 n)
    (nativeD5OriginalCechCoefficientOrderedTuplePoint K E n)

theorem nativeD5OriginalCechCoefficientOrderedAddEquiv_read (n : ℕ)
    (c : NativeD5OriginalCechSectionSlots K E ⊤ n) (s : Intersection 6 n) :
    nativeD5OriginalCechCoefficientOrderedAddEquiv K E n c (nativeCechStacksOrderedIndex 6 n s) =
      nativeActualCechOpenSectionAddCast E
        (nativeD5OriginalCechTupleOpen_orderedWindow K s).symm (c s) := by
  rw [nativeD5OriginalCechCoefficientOrderedAddEquiv, nativeActualCechIndexedAddEquiv_read,
    nativeD5OriginalCechCoefficientOrderedTuplePoint]
  rfl

#print axioms nativeD5OriginalCechCoefficientOrderedAddEquiv
#print axioms nativeD5OriginalCechCoefficientOrderedAddEquiv_read
end HigherReconstruction.D5ActualAffine
end
