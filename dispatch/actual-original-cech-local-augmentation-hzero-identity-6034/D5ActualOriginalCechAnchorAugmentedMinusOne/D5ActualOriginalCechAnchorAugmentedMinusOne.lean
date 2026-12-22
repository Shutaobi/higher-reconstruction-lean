import D5ActualOriginalCechAnchorHZero
import D5ActualOriginalCechCoefficientAugmentationLeg

/-! The actual local augmentation into the product of singleton
coefficients. Its source is Γ(V,T) in degree -1, and the previously
constructed H₀ retracts it on the same anchored test open. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue
universe u
variable (K : Type u) [Field K] [CharZero K]
variable (T : (literalSixChartScheme K).Modules) (V : (literalSixChartScheme K).Opens)

def nativeD5OriginalCechSectionAugmentation :
    chartSections V T →ₗ[chartRing V] NativeD5OriginalCechSectionSlots K T V 0 :=
  LinearMap.pi fun s => ((nativeD5OriginalCechAugmentationLeg K T s.val).val.app (op V)).hom

theorem nativeD5OriginalCechSectionAugmentation_apply (x : chartSections V T) (s : Intersection 6 0) :
    nativeD5OriginalCechSectionAugmentation K T V x s =
      (nativeD5OriginalCechAugmentationLeg K T s.val).val.app (op V) x :=
  rfl

theorem nativeD5OriginalCechAnchor_augmentedMinusOne_apply (a : Fin 6)
    (h : V ≤ nativeD5OriginalSixOrderedAtlas K a) (x : chartSections V T) :
    nativeD5OriginalCechAnchorH_zero K T V a h (nativeD5OriginalCechSectionAugmentation K T V x) = x :=
  (nativeD5OriginalCechAnchorSingletonSectionEquiv K T V a h).symm_apply_apply x

theorem nativeD5OriginalCechAnchor_augmentedMinusOne (a : Fin 6)
    (h : V ≤ nativeD5OriginalSixOrderedAtlas K a) :
    (nativeD5OriginalCechAnchorH_zero K T V a h).comp (nativeD5OriginalCechSectionAugmentation K T V) =
      LinearMap.id := by
  ext x
  exact nativeD5OriginalCechAnchor_augmentedMinusOne_apply K T V a h x

#print axioms nativeD5OriginalCechSectionAugmentation
#print axioms nativeD5OriginalCechSectionAugmentation_apply
#print axioms nativeD5OriginalCechAnchor_augmentedMinusOne_apply
#print axioms nativeD5OriginalCechAnchor_augmentedMinusOne
end HigherReconstruction.D5ActualAffine
end
