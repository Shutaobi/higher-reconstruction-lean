import D5ActualOriginalEndSheafTopPositiveCoh
import D5ActualOriginalCechStacksOrderedSign
import D5ActualOriginalCechStacksOrderedWindow

/-! Stacks' position sum on the literal original cover and actual
window restrictions. Elaborate on the bundled sections of a module
sheaf and then specialize that very equality to End(T). -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue
open scoped BigOperators
universe u
variable (K : Type u) [Field K] [CharZero K]

def nativeD5OriginalCechStacksPositionIdentity
    (E : (literalSixChartScheme K).Modules)
    (n : ℕ) (c : NativeD5OriginalCechSectionSlots K E ⊤ n)
    (s : Intersection 6 (n + 1)) : Prop :=
    (nativeD5OriginalCechSectionDifferential K E ⊤ n c s :
        chartSections (nativeD5OriginalCechWindow K ⊤ s.val) E) =
      ∑ j : Fin ((n + 1) + 1), (((-1 : ℤ) ^ (j : ℕ)) •
        E.val.map (nativeD5OriginalCechWindow_restriction K ⊤
          (Finset.erase_subset (nativeCechStacksFace s j).val s.val)).op
          (c (face s (nativeCechStacksFace s j))) :
          chartSections (nativeD5OriginalCechWindow K ⊤ s.val) E)

private theorem nativeD5OriginalCechSectionDifferential_stacksPositions_bundle
    (E : (literalSixChartScheme K).Modules)
    (n : ℕ) (c : NativeD5OriginalCechSectionSlots K E ⊤ n)
    (s : Intersection 6 (n + 1)) :
    nativeD5OriginalCechStacksPositionIdentity K E n c s := by
  unfold nativeD5OriginalCechStacksPositionIdentity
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

theorem nativeD5OriginalEndSheafTopDifferential_stacksPositions
    (T : (literalSixChartScheme K).Modules)
    (n : ℕ) (c : NativeD5OriginalCechSectionSlots K (nativeActualMeetEndModuleSheaf T) ⊤ n)
    (s : Intersection 6 (n + 1)) :
    nativeD5OriginalCechStacksPositionIdentity K (nativeActualMeetEndModuleSheaf T) n c s :=
  nativeD5OriginalCechSectionDifferential_stacksPositions_bundle K
    (nativeActualMeetEndModuleSheaf T) n c s

#print axioms nativeD5OriginalEndSheafTopDifferential_stacksPositions
end HigherReconstruction.D5ActualAffine
end
