import D5ActualOriginalCechCoefficientFaceComposition
import D5ActualOriginalCechSectionDifferential
import D5ActualOriginalCechAnchorAugmentedMinusOne

/-! The actual degree-zero differential kills the actual
augmentation on every test open. Each of the two actual
singleton restrictions equals the same T-section on the pair;
the ordered two signs then cancel. -/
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

theorem nativeD5OriginalCechSectionDifferential_comp_augmentation_zero :
    (nativeD5OriginalCechSectionDifferential K T V 0).comp
      (nativeD5OriginalCechSectionAugmentation K T V) = 0 := by
  apply LinearMap.ext
  intro x
  funext s
  let A := chartSections V (nativeD5OriginalCechCoefficientSheaf K T s.val)
  let c := nativeD5OriginalCechSectionAugmentation K T V x
  let y : A := (nativeD5OriginalCechAugmentationLeg K T s.val).val.app (op V) x
  let g (i : Face s.val) : A :=
    (nativeD5OriginalCechCoefficientFace K T (Finset.erase_subset i.val s.val)).val.app (op V) (c (face s i))
  have read (i : Face s.val) : g i = y :=
    (congrArg (fun z : chartSections V (nativeD5OriginalCechCoefficientSheaf K T (face s i).val) =>
      ((nativeD5OriginalCechCoefficientFace K T (Finset.erase_subset i.val s.val)).val.app (op V) z : A))
      (nativeD5OriginalCechSectionAugmentation_apply K T V x (face s i))).trans
      (nativeD5OriginalCechCoefficientFace_comp_augmentationLeg K T V (Finset.erase_subset i.val s.val) x)
  have result : nativeD5OriginalCechSectionDifferential K T V 0 c s = (0 : A) := by
    calc
      _ = ∑ i : Face s.val, (sign s.val i.val • g i : A) :=
        nativeD5OriginalCechSectionDifferential_apply K T V 0 c s
      _ = ∑ i : Face s.val, (sign s.val i.val • y : A) := by
        apply Finset.sum_congr rfl
        intro i _
        exact congrArg (fun z : A => sign s.val i.val • z) (read i)
      _ = (∑ i : Face s.val, sign s.val i.val) • y := by rw [Finset.sum_smul]
      _ = _ := by rw [twoSigns s, zero_smul]
  exact result

#print axioms nativeD5OriginalCechSectionDifferential_comp_augmentation_zero
end HigherReconstruction.D5ActualAffine
end
