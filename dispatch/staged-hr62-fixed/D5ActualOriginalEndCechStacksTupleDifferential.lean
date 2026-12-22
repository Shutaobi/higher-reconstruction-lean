import D5ActualOriginalEndCechStacksTupleFaceRead
import D5ActualOriginalEndSheafTopStacksPositions

/-! The native differential is conjugate to the Stacks increasing-
tuple position sum with the actual restriction maps of End(T).
This is an additive Čech comparison, not a derived section or
vanishing claim. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue
open scoped BigOperators
universe u
variable (K : Type u) [Field K] [CharZero K]
variable (T : (literalSixChartScheme K).Modules)

def nativeD5OriginalEndCechOrderedDifferential (n : ℕ)
    (c : NativeD5OriginalEndCechOrderedSlots K T n) :
    NativeD5OriginalEndCechOrderedSlots K T (n + 1) :=
  fun t =>
    let E := nativeActualMeetEndModuleSheaf T
    ∑ j : Fin ((n + 1) + 1), (((-1 : ℤ) ^ (j : ℕ)) •
      E.val.map (nativeD5OriginalCechTupleDrop K t j).op
        (c ((Fin.succAboveOrderEmb j).trans t)) :
        chartSections (nativeD5OriginalCechTupleOpen K t) E)

theorem nativeD5OriginalEndCechOrderedDifferential_compare (n : ℕ)
    (c : NativeD5OriginalCechSectionSlots K (nativeActualMeetEndModuleSheaf T) ⊤ n) :
    nativeD5OriginalEndCechOrderedAddEquiv K T (n + 1)
      (nativeD5OriginalEndSheafTopDifferential K T n c) =
      nativeD5OriginalEndCechOrderedDifferential K T n
        (nativeD5OriginalEndCechOrderedAddEquiv K T n c) := by
  funext t
  obtain ⟨s, rfl⟩ := (nativeCechStacksOrderedIndex 6 (n + 1)).surjective t
  rw [nativeD5OriginalEndCechOrderedAddEquiv_read]
  have hs := nativeD5OriginalEndSheafTopDifferential_stacksPositions K T n c s
  unfold nativeD5OriginalCechStacksPositionIdentity at hs
  rw [hs, map_sum]
  unfold nativeD5OriginalEndCechOrderedDifferential
  apply Finset.sum_congr rfl
  intro j _
  rw [map_zsmul]
  exact congrArg
    (fun x : chartSections (nativeD5OriginalCechTupleOpen K (nativeCechStacksOrderedIndex 6 (n + 1) s))
      (nativeActualMeetEndModuleSheaf T) => ((-1 : ℤ) ^ (j : ℕ)) • x)
    (nativeD5OriginalEndCechOrdered_addCast_restriction K T n c s j)

#print axioms nativeD5OriginalEndCechOrderedDifferential_compare
end HigherReconstruction.D5ActualAffine
end
