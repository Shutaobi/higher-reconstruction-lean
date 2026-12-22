import D5ActualOriginalCechSectionOpenRestriction
import D5ActualOriginalCechSectionDifferential
import D5ActualOriginalCechAnchorAugmentedMinusOne

/-! The actual signed ordered differential and augmented section
map commute with restriction on the original dependent products.
This is naturality on the same original T; no local-anchor
naturality, exactness, or derived comparison is claimed. -/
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
variable {V W : (literalSixChartScheme K).Opens} (h : W ≤ V)

theorem nativeD5OriginalCechSectionDifferential_openRestriction
    (n : ℕ) (c : NativeD5OriginalCechSectionSlots K T V n) :
    nativeD5OriginalCechSectionOpenRestriction K T h (n + 1)
        (nativeD5OriginalCechSectionDifferential K T V n c) =
      nativeD5OriginalCechSectionDifferential K T W n
        (nativeD5OriginalCechSectionOpenRestriction K T h n c) := by
  funext s
  let A := chartSections V (nativeD5OriginalCechCoefficientSheaf K T s.val)
  let B := chartSections W (nativeD5OriginalCechCoefficientSheaf K T s.val)
  let R : A →+ B := nativeD5OriginalCechCoefficientOpenRestriction K T h s.val
  let z := nativeD5OriginalCechSectionOpenRestriction K T h n c
  let g (i : Face s.val) : A :=
    (nativeD5OriginalCechCoefficientFace K T (Finset.erase_subset i.val s.val)).val.app
      (op V) (c (face s i))
  let k (i : Face s.val) : B :=
    (nativeD5OriginalCechCoefficientFace K T (Finset.erase_subset i.val s.val)).val.app
      (op W) (z (face s i))
  have square (i : Face s.val) : R (g i) = k i :=
    nativeD5OriginalCechCoefficientFace_openRestriction K T h (Finset.erase_subset i.val s.val)
      (c (face s i))
  calc
    R (nativeD5OriginalCechSectionDifferential K T V n c s) =
        R (∑ i : Face s.val, (sign s.val i.val • g i : A)) :=
      congrArg (fun x : A => R x) (nativeD5OriginalCechSectionDifferential_apply K T V n c s)
    _ = ∑ i : Face s.val, R (sign s.val i.val • g i) := by rw [map_sum]
    _ = ∑ i : Face s.val, (sign s.val i.val • k i : B) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [map_zsmul, square i]
    _ = nativeD5OriginalCechSectionDifferential K T W n z s :=
      (nativeD5OriginalCechSectionDifferential_apply K T W n z s).symm

theorem nativeD5OriginalCechSectionAugmentation_openRestriction (x : chartSections V T) :
    nativeD5OriginalCechSectionOpenRestriction K T h 0 (nativeD5OriginalCechSectionAugmentation K T V x) =
      nativeD5OriginalCechSectionAugmentation K T W (T.val.presheaf.map (homOfLE h).op x) := by
  funext s
  let A := chartSections V (nativeD5OriginalCechCoefficientSheaf K T s.val)
  let R := nativeD5OriginalCechCoefficientOpenRestriction K T h s.val
  let y : chartSections W T := T.val.presheaf.map (homOfLE h).op x
  calc
    R (nativeD5OriginalCechSectionAugmentation K T V x s) =
        R ((nativeD5OriginalCechAugmentationLeg K T s.val).val.app (op V) x) :=
      congrArg (fun z : A => R z) (nativeD5OriginalCechSectionAugmentation_apply K T V x s)
    _ = (nativeD5OriginalCechAugmentationLeg K T s.val).val.app (op W) y :=
      nativeD5OriginalCechAugmentationLeg_openRestriction K T h s.val x
    _ = nativeD5OriginalCechSectionAugmentation K T W y s :=
      (nativeD5OriginalCechSectionAugmentation_apply K T W y s).symm

#print axioms nativeD5OriginalCechSectionDifferential_openRestriction
#print axioms nativeD5OriginalCechSectionAugmentation_openRestriction
end HigherReconstruction.D5ActualAffine
end
