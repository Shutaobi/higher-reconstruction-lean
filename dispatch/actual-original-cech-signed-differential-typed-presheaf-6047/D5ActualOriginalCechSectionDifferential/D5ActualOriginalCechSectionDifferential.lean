import D5ActualOriginalCechAnchorHPositive
import D5ActualOriginalCechCoefficientFace

/-! The ordinary differential coefficient on one fixed open V of
the original scheme. The native ordered sum uses precisely the
original coefficient-face morphisms on the same T, and may be read
on the actual windows. No exactness or global comparison is claimed. -/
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

abbrev NativeD5OriginalCechSectionCoefficient (s : Finset (Fin 6)) : Type u :=
  (chartSections V (nativeD5OriginalCechCoefficientSheaf K T s) : Type u)

def nativeD5OriginalCechSectionRestrictions :
    Restrictions (B := (literalSixChartScheme K).presheaf.obj (op V)) (m := 6)
      (NativeD5OriginalCechSectionCoefficient K T V) :=
  fun s i => ((nativeD5OriginalCechCoefficientFace K T (Finset.erase_subset i.val s)).val.app (op V)).hom

def nativeD5OriginalCechSectionDifferential (n : ℕ) :
    NativeD5OriginalCechSectionSlots K T V n →ₗ[chartRing V]
      NativeD5OriginalCechSectionSlots K T V (n + 1) :=
  delta (B := (literalSixChartScheme K).presheaf.obj (op V))
    (nativeD5OriginalCechSectionRestrictions K T V) n

theorem nativeD5OriginalCechSectionDifferential_apply
    (n : ℕ) (c : NativeD5OriginalCechSectionSlots K T V n) (s : Intersection 6 (n + 1)) :
    nativeD5OriginalCechSectionDifferential K T V n c s =
      ∑ i : Face s.val, (sign s.val i.val •
        (nativeD5OriginalCechCoefficientFace K T (Finset.erase_subset i.val s.val)).val.app
          (op V) (c (face s i)) : NativeD5OriginalCechSectionCoefficient K T V s.val) :=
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

#print axioms nativeD5OriginalCechSectionRestrictions
#print axioms nativeD5OriginalCechSectionDifferential
#print axioms nativeD5OriginalCechSectionDifferential_apply
#print axioms nativeD5OriginalCechSectionDifferential_apply_actualWindow
end HigherReconstruction.D5ActualAffine
end
