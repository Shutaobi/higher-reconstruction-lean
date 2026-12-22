import D5ActualOriginalCechAnchorHPositive
import D5ActualOriginalCechSectionRestrictionLinear

/-! The signed sum of the actual linear face restrictions. The
integer signs and support deletion are those of the existing ordered
Čech row. Only the fixed-open differential and its section read are
asserted here. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue
open scoped BigOperators
universe u
variable (K : Type u) [Field K] [CharZero K]
variable (T : (literalSixChartScheme K).Modules) (V : (literalSixChartScheme K).Opens)

def nativeD5OriginalCechSectionDifferential (n : ℕ) :
    NativeD5OriginalCechSectionSlots K T V n →ₗ[chartRing V]
      NativeD5OriginalCechSectionSlots K T V (n + 1) :=
  LinearMap.pi fun s =>
    ∑ i : Face s.val, sign s.val i.val •
      (nativeD5OriginalCechSectionRestrictions K T V s.val i).comp (LinearMap.proj (face s i))

theorem nativeD5OriginalCechSectionDifferential_apply
    (n : ℕ) (c : NativeD5OriginalCechSectionSlots K T V n) (s : Intersection 6 (n + 1)) :
    nativeD5OriginalCechSectionDifferential K T V n c s =
      ∑ i : Face s.val, (sign s.val i.val •
        (nativeD5OriginalCechCoefficientFace K T (Finset.erase_subset i.val s.val)).val.app
          (op V) (c (face s i)) : NativeD5OriginalCechSectionCoefficient K T V s.val) := by
  change (∑ i : Face s.val, sign s.val i.val •
      (nativeD5OriginalCechSectionRestrictions K T V s.val i).comp (LinearMap.proj (face s i))) c = _
  rw [LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rfl

theorem nativeD5OriginalCechSectionDifferential_apply_actualWindow
    (n : ℕ) (c : NativeD5OriginalCechSectionSlots K T V n) (s : Intersection 6 (n + 1)) :
    (nativeD5OriginalCechSectionDifferential K T V n c s :
        chartSections (nativeD5OriginalCechWindow K V s.val) T) =
      ∑ i : Face s.val, (sign s.val i.val •
        T.val.map (nativeD5OriginalCechWindow_restriction K V (Finset.erase_subset i.val s.val)).op
          (c (face s i)) : chartSections (nativeD5OriginalCechWindow K V s.val) T) := by
  refine (nativeD5OriginalCechSectionDifferential_apply K T V n c s).trans ?_
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg (fun y : chartSections (nativeD5OriginalCechWindow K V s.val) T =>
    sign s.val i.val • y)
    (nativeD5OriginalCechCoefficientFace_sections K T (Finset.erase_subset i.val s.val) V (c (face s i)))

#print axioms nativeD5OriginalCechSectionDifferential
#print axioms nativeD5OriginalCechSectionDifferential_apply
#print axioms nativeD5OriginalCechSectionDifferential_apply_actualWindow
end HigherReconstruction.D5ActualAffine
end
