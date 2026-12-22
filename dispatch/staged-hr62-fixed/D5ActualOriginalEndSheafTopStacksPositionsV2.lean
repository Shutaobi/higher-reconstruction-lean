import D5ActualOriginalEndSheafTopPositiveCoh
import D5ActualOriginalCechStacksOrderedSign
import D5ActualOriginalCechStacksOrderedWindow

/-! Actual original End-sheaf differential as the Stacks sum on
positions of an increasing tuple. WindowDrop supplies the exact
tuple restriction, not just a comparison up to signs. -/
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

theorem nativeD5OriginalEndSheafTopDifferential_stacksPositions
    (n : ℕ) (c : NativeD5OriginalCechSectionSlots K (nativeActualMeetEndModuleSheaf T) ⊤ n)
    (s : Intersection 6 (n + 1)) :
    let E := nativeActualMeetEndModuleSheaf T
    (nativeD5OriginalEndSheafTopDifferential K T n c s :
        chartSections (nativeD5OriginalCechWindow K ⊤ s.val) E) =
      ∑ j : Fin ((n + 1) + 1), (((-1 : ℤ) ^ (j : ℕ)) •
        (E.val.map (nativeD5OriginalCechWindow_restriction K ⊤
          (Finset.erase_subset (nativeCechStacksFace s j).val s.val)).op
          (c (face s (nativeCechStacksFace s j))) :
            chartSections (nativeD5OriginalCechWindow K ⊤ s.val) E) :
          chartSections (nativeD5OriginalCechWindow K ⊤ s.val) E) := by
  let E := nativeActualMeetEndModuleSheaf T
  let f (i : Face s.val) : chartSections (nativeD5OriginalCechWindow K ⊤ s.val) E :=
    sign s.val i.val • E.val.map
      (nativeD5OriginalCechWindow_restriction K ⊤ (Finset.erase_subset i.val s.val)).op
      (c (face s i))
  calc
    _ = ∑ i : Face s.val, f i :=
      nativeD5OriginalCechSectionDifferential_apply_actualWindow K E ⊤ n c s
    _ = ∑ j : Fin ((n + 1) + 1), f (nativeCechStacksFace s j) :=
      (Equiv.sum_comp (nativeCechStacksFace s).toEquiv f).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      dsimp only [f]
      rw [nativeCechStacksOrderedIndex_sign s j]

#print axioms nativeD5OriginalEndSheafTopDifferential_stacksPositions
end HigherReconstruction.D5ActualAffine
end
