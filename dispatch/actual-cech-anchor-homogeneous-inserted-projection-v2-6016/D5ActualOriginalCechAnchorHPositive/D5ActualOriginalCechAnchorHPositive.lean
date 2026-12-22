import D5ActualOriginalCechAnchorFaceSectionEquiv
import HigherReconstruction.D5GeoCechRestrictions

/-! The local support-product map from Čech degree n+1 to degree n
on one actual anchored open. Degree n has supports of cardinality
n+1; the empty augmentation support is not one of these slots.
No cochain identity or derived comparison is asserted. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue
universe u

def nativeD5OriginalCechAnchorInsertIndex {n : ℕ} (a : Fin 6)
    (s : Intersection 6 n) (ha : a ∉ s.val) : Intersection 6 (n + 1) :=
  ⟨insert a s.val, by rw [Finset.card_insert_of_notMem ha, s.property]⟩

variable (K : Type u) [Field K] [CharZero K]
variable (T : (literalSixChartScheme K).Modules) (V : (literalSixChartScheme K).Opens)
variable (a : Fin 6) (h : V ≤ nativeD5OriginalSixOrderedAtlas K a)

abbrev NativeD5OriginalCechSectionSlots (n : ℕ) :=
  ∀ s : Intersection 6 n, chartSections V (nativeD5OriginalCechCoefficientSheaf K T s.val)

def nativeD5OriginalCechAnchorH_positive (n : ℕ) :
    NativeD5OriginalCechSectionSlots K T V (n + 1) →ₗ[chartRing V]
      NativeD5OriginalCechSectionSlots K T V n :=
  LinearMap.pi fun s =>
    if ha : a ∈ s.val then 0 else
      sign (insert a s.val) a •
        (nativeD5OriginalCechAnchorFaceSectionEquiv K T V a h s.val).symm.toLinearMap.comp
          (LinearMap.proj (nativeD5OriginalCechAnchorInsertIndex a s ha))

theorem nativeD5OriginalCechAnchorH_positive_apply_present (n : ℕ)
    (c : NativeD5OriginalCechSectionSlots K T V (n + 1)) (s : Intersection 6 n) (ha : a ∈ s.val) :
    nativeD5OriginalCechAnchorH_positive K T V a h n c s = 0 := by
  simp [nativeD5OriginalCechAnchorH_positive, ha]

theorem nativeD5OriginalCechAnchorH_positive_apply_absent (n : ℕ)
    (c : NativeD5OriginalCechSectionSlots K T V (n + 1)) (s : Intersection 6 n) (ha : a ∉ s.val) :
    nativeD5OriginalCechAnchorH_positive K T V a h n c s =
      sign (insert a s.val) a •
        (nativeD5OriginalCechAnchorFaceSectionEquiv K T V a h s.val).symm
          (c (nativeD5OriginalCechAnchorInsertIndex a s ha)) := by
  simp [nativeD5OriginalCechAnchorH_positive, ha]
  -- Projection evaluates at the inserted support; the two witnesses
  -- of a ∉ s give the same Finset-subtype coordinate.
  rfl

#print axioms nativeD5OriginalCechAnchorInsertIndex
#print axioms nativeD5OriginalCechAnchorH_positive
#print axioms nativeD5OriginalCechAnchorH_positive_apply_present
#print axioms nativeD5OriginalCechAnchorH_positive_apply_absent
end HigherReconstruction.D5ActualAffine
end
