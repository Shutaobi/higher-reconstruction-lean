import D5ActualOriginalCechStacksSectionOpenCast
import D5ActualOriginalCechStacksOrderedWindow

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
    chartSections (nativeD5OriginalCechWindow K ⊤ s.val) (nativeActualMeetEndModuleSheaf T) ≃+
      chartSections (nativeD5OriginalCechTupleOpen K (nativeCechStacksOrderedIndex 6 n s))
        (nativeActualMeetEndModuleSheaf T) :=
  nativeActualCechOpenSectionAddCast (nativeActualMeetEndModuleSheaf T)
    (nativeD5OriginalCechTupleOpen_orderedWindow K s).symm

private def nativeD5OriginalEndCechTupleEquiv (n : ℕ) :
    NativeD5OriginalCechSectionSlots K (nativeActualMeetEndModuleSheaf T) ⊤ n ≃
      NativeD5OriginalEndCechOrderedSlots K T n :=
  (nativeCechStacksOrderedIndex 6 n).piCongr (fun s => (nativeD5OriginalEndCechTuplePoint K T n s).toEquiv)

private theorem nativeD5OriginalEndCechTupleEquiv_read (n : ℕ)
    (c : NativeD5OriginalCechSectionSlots K (nativeActualMeetEndModuleSheaf T) ⊤ n)
    (s : Intersection 6 n) :
    nativeD5OriginalEndCechTupleEquiv K T n c (nativeCechStacksOrderedIndex 6 n s) =
      nativeD5OriginalEndCechTuplePoint K T n s (c s) :=
  Equiv.piCongr_apply_apply (nativeCechStacksOrderedIndex 6 n)
    (fun j => (nativeD5OriginalEndCechTuplePoint K T n j).toEquiv) c s

def nativeD5OriginalEndCechOrderedAddEquiv (n : ℕ) :
    NativeD5OriginalCechSectionSlots K (nativeActualMeetEndModuleSheaf T) ⊤ n ≃+
      NativeD5OriginalEndCechOrderedSlots K T n where
  toEquiv := nativeD5OriginalEndCechTupleEquiv K T n
  map_add' x y := by
    funext t
    obtain ⟨s, rfl⟩ := (nativeCechStacksOrderedIndex 6 n).surjective t
    change nativeD5OriginalEndCechTupleEquiv K T n (x + y) (nativeCechStacksOrderedIndex 6 n s) =
      nativeD5OriginalEndCechTupleEquiv K T n x (nativeCechStacksOrderedIndex 6 n s) +
        nativeD5OriginalEndCechTupleEquiv K T n y (nativeCechStacksOrderedIndex 6 n s)
    simp only [nativeD5OriginalEndCechTupleEquiv_read]
    exact (nativeD5OriginalEndCechTuplePoint K T n s).map_add (x s) (y s)

theorem nativeD5OriginalEndCechOrderedAddEquiv_read (n : ℕ)
    (c : NativeD5OriginalCechSectionSlots K (nativeActualMeetEndModuleSheaf T) ⊤ n)
    (s : Intersection 6 n) :
    nativeD5OriginalEndCechOrderedAddEquiv K T n c (nativeCechStacksOrderedIndex 6 n s) =
      nativeActualCechOpenSectionAddCast (nativeActualMeetEndModuleSheaf T)
        (nativeD5OriginalCechTupleOpen_orderedWindow K s).symm (c s) :=
  nativeD5OriginalEndCechTupleEquiv_read K T n c s

#print axioms nativeD5OriginalEndCechOrderedAddEquiv
#print axioms nativeD5OriginalEndCechOrderedAddEquiv_read
end HigherReconstruction.D5ActualAffine
end
