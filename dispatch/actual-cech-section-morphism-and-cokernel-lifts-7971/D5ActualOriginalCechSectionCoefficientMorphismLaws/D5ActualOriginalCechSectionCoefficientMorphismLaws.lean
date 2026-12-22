import D5ActualOriginalCechSectionCoefficientMorphism
import D5ActualOriginalCechAnchorAugmentedMinusOne

/-! Composition, zero, and the literal augmentation for a
coefficient morphism on the same original fixed open. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue
universe u
variable (K : Type u) [Field K] [CharZero K]
variable {M N P : (literalSixChartScheme K).Modules}
variable (V : (literalSixChartScheme K).Opens)

theorem nativeD5OriginalCechCochainsOnMorphism_comp (q : M ⟶ N) (r : N ⟶ P)
    (n : ℕ) (x : NativeD5OriginalCechSectionSlots K M V n) :
    nativeD5OriginalCechCochainsOnMorphism K (q ≫ r) V n x =
      nativeD5OriginalCechCochainsOnMorphism K r V n
        (nativeD5OriginalCechCochainsOnMorphism K q V n x) := by
  funext s
  let W := nativeD5OriginalCechWindow K V s.val
  change ((q ≫ r).val.app (op W) (x s) : chartSections W P) =
    r.val.app (op W) (q.val.app (op W) (x s))
  rfl

theorem nativeD5OriginalCechCochainsOnMorphism_zero
    (n : ℕ) (x : NativeD5OriginalCechSectionSlots K M V n) :
    nativeD5OriginalCechCochainsOnMorphism K (0 : M ⟶ N) V n x = 0 := by
  funext s
  let W := nativeD5OriginalCechWindow K V s.val
  change ((0 : M ⟶ N).val.app (op W) (x s) : chartSections W N) = 0
  rfl

theorem nativeD5OriginalCechCochainsOnMorphism_augmentation
    (q : M ⟶ N) (x : chartSections V M) :
    nativeD5OriginalCechCochainsOnMorphism K q V 0
        (nativeD5OriginalCechSectionAugmentation K M V x) =
      nativeD5OriginalCechSectionAugmentation K N V (q.val.app (op V) x) := by
  funext s
  let A := chartSections V (nativeD5OriginalCechCoefficientSheaf K M s.val)
  let Q := nativeD5OriginalCechCoefficientOnMorphism K q V s.val
  calc
    Q (nativeD5OriginalCechSectionAugmentation K M V x s) =
        Q ((nativeD5OriginalCechAugmentationLeg K M s.val).val.app (op V) x) :=
      congrArg (fun a : A => Q a) (nativeD5OriginalCechSectionAugmentation_apply K M V x s)
    _ = (nativeD5OriginalCechAugmentationLeg K N s.val).val.app (op V) (q.val.app (op V) x) :=
      nativeD5OriginalCechCoefficientOnMorphism_augmentationLeg K q V s.val x
    _ = nativeD5OriginalCechSectionAugmentation K N V (q.val.app (op V) x) s :=
      (nativeD5OriginalCechSectionAugmentation_apply K N V (q.val.app (op V) x) s).symm

#print axioms nativeD5OriginalCechCochainsOnMorphism_comp
#print axioms nativeD5OriginalCechCochainsOnMorphism_zero
#print axioms nativeD5OriginalCechCochainsOnMorphism_augmentation
end HigherReconstruction.D5ActualAffine
end
