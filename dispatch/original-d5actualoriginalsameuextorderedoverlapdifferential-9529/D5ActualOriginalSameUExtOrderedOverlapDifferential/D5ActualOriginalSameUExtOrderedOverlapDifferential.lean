import D5ActualOriginalCechOrderedSingletonPairDifferential
import D5ActualOriginalSameUExtAnchorCoordinateFace

/-! At a genuine original overlap, the signed differential of the
actual first coordinate is the augmentation of the b-coordinate
minus the a-coordinate. The two original face arrows are retained;
there is no comparison to any alternative glued bundle. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue
universe u

variable (K : Type u) [Field K] [CharZero K] (T : (literalSixChartScheme K).Modules)
variable (c : NativeD5OriginalCechSectionSlots K (nativeActualMeetEndModuleSheaf T) ⊤ 1)

theorem nativeD5OriginalSameUExt_orderedOverlapDifferential
    (a b : Fin 6) (hab : a < b) (V : (literalSixChartScheme K).Opens)
    (ha : V ≤ nativeD5OriginalSixOrderedAtlas K a) (hb : V ≤ nativeD5OriginalSixOrderedAtlas K b)
    (w : chartSections V (nativeD5OriginalSameUExtTwistedKernel K T c)) :
    let t := nativeD5OriginalCechOrderedSingletonPair a b hab
    let x : NativeD5OriginalCechSectionSlots K T V 0 :=
      (nativeD5OriginalSameUExtTwistedKernel_fst K T c).val.app (op V) w
    let rₐ : chartSections V T := nativeD5OriginalSameUExtAnchorInclusionRetract K T c V a ha w
    let rᵦ : chartSections V T := nativeD5OriginalSameUExtAnchorInclusionRetract K T c V b hb w
    nativeD5OriginalCechSectionDifferential K T V 0 x t =
      (nativeD5OriginalCechAugmentationLeg K T t.val).val.app (op V) (rᵦ - rₐ) := by
  let sₐ := nativeD5OriginalCechAnchorSingletonIndex a
  let sᵦ := nativeD5OriginalCechAnchorSingletonIndex b
  let t := nativeD5OriginalCechOrderedSingletonPair a b hab
  let x : NativeD5OriginalCechSectionSlots K T V 0 :=
    (nativeD5OriginalSameUExtTwistedKernel_fst K T c).val.app (op V) w
  let A := chartSections V T
  let B := chartSections V (nativeD5OriginalCechCoefficientSheaf K T t.val)
  let e : A →ₗ[chartRing V] B := ((nativeD5OriginalCechAugmentationLeg K T t.val).val.app (op V)).hom
  let rₐ : A := nativeD5OriginalSameUExtAnchorInclusionRetract K T c V a ha w
  let rᵦ : A := nativeD5OriginalSameUExtAnchorInclusionRetract K T c V b hb w
  let pᵦ : sᵦ.val ⊆ t.val := Finset.subset_insert a sᵦ.val
  let pₐ : sₐ.val ⊆ t.val := nativeD5OriginalCechDegreeZero_anchor_subset sᵦ a
  let L : B := (nativeD5OriginalCechCoefficientFace K T pᵦ).val.app (op V) (x sᵦ)
  let R : B := (nativeD5OriginalCechCoefficientFace K T pₐ).val.app (op V) (x sₐ)
  have hL : L = e rᵦ := nativeD5OriginalSameUExtAnchorCoordinate_face K T c V b hb t.val pᵦ w
  have hR : R = e rₐ := nativeD5OriginalSameUExtAnchorCoordinate_face K T c V a ha t.val pₐ w
  calc
    _ = L - R := nativeD5OriginalCechOrderedSingletonPair_differential K T V a b hab x
    _ = e rᵦ - e rₐ := congrArg₂ (fun l r : B => l - r) hL hR
    _ = e (rᵦ - rₐ) := (map_sub e rᵦ rₐ).symm

#print axioms nativeD5OriginalSameUExt_orderedOverlapDifferential
end HigherReconstruction.D5ActualAffine
end
