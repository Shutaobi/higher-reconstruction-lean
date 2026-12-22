import D5ActualPublishedCompletedOriginalMarkedMatrixActualFace
import D5ActualEndOpenEqualityTransport
import D5ActualCechOriginalAugmentationAlg

/-! The same actual published singleton equality is equivalent to its inverse-open read. No gluing or marked global comparison is an input. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Affine
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HROriginalSecondSixthGlue HROriginalKMSixArcGlued HROriginalKMSixArcToOld
open HROriginalKMSixCompletedToArc HROriginalPublishedIndependentCompleted
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)
variable (T₀ : (literalSixChartScheme K).Modules) (T₁ : (originalSixArcGlued K c).Modules)
variable (T : (publishedIndependentCompleted K c i hi).Modules)
variable (η₁ : NativeActualRelativeSectionUnit (originalSixArcToOld K c) T₀ T₁)
variable (η₂ : NativeActualRelativeSectionUnit (originalSixCompletedToArc K c i hi) T₁
  (nativeD5PublishedBundleAsNative K c i hi T))
variable (aff₁ : η₁.AffineLocalTensorInput) (aff₂ : η₂.AffineLocalTensorInput)
variable (j₀ : nativeStructureModule (literalSixChartScheme K) ⟶ T₀)
variable (p₀ : T₀ ⟶ nativeStructureModule (literalSixChartScheme K))

private theorem publishedOriginalAugmentationSingleton_nonempty (s : Intersection 6 0) : s.val.Nonempty :=
  Finset.card_pos.mp (s.property.symm ▸ Nat.succ_pos 0)

theorem nativeD5PublishedCompletedOriginalAugmentSingleton_eq_matrix_iff_inverse
    (F : End T) (s : Intersection 6 0) :
    let A := nativeD5PublishedCompletedOrderedAtlas K c i hi
    let a := nativeD5PublishedCompletedOriginalSurfaceGamma K c i hi
    let V := nativeD5PublishedCompletedOriginalInverseFace K c i hi s.val
    let hs := publishedOriginalAugmentationSingleton_nonempty s
    (nativeActualCechOriginalAugmentation T A a F s =
      nativeD5PublishedCompletedOriginalMarkedMatrixOnFace K c i hi T₀ T₁ T η₁ η₂ aff₁ aff₂ j₀ p₀ s.val hs) ↔
      evalLinear V T F =
        nativeD5PublishedCompletedOriginalMarkedMatrixOnInverseFace K c i hi T₀ T₁ T η₁ η₂ aff₁ aff₂ j₀ p₀ s.val hs := by
  let A := nativeD5PublishedCompletedOrderedAtlas K c i hi
  let a := nativeD5PublishedCompletedOriginalSurfaceGamma K c i hi
  let V := nativeD5PublishedCompletedOriginalInverseFace K c i hi s.val
  let W := nativeAtlasFiniteIntersection A s.val
  let hs := publishedOriginalAugmentationSingleton_nonempty s
  let h : V = W := nativeD5PublishedCompletedOriginalFiniteFace_actualInverse K c i hi s.val
  letI : Algebra (Surface c) (NativeActualEndOnOpen T V) := nativeActualEndOnOpenBaseAlgebra a V T
  letI : Algebra (Surface c) (NativeActualEndOnOpen T W) := nativeActualEndOnOpenBaseAlgebra a W T
  let e := nativeActualEndOpenAlgebraCongr a T h
  let E := nativeD5PublishedCompletedOriginalMarkedMatrixOnInverseFace K c i hi T₀ T₁ T η₁ η₂
    aff₁ aff₂ j₀ p₀ s.val hs
  have read : nativeActualCechOriginalAugmentation T A a F s = e (evalLinear V T F) :=
    (nativeActualCechOriginalAugmentation_reads T A a F s).trans
      (nativeActualEndOpenAlgebraCongr_eval a T h F).symm
  have matrix : nativeD5PublishedCompletedOriginalMarkedMatrixOnFace K c i hi T₀ T₁ T η₁ η₂
      aff₁ aff₂ j₀ p₀ s.val hs = e E := rfl
  constructor
  · intro he
    exact e.injective ((read.symm.trans he).trans matrix)
  · intro he
    exact (read.trans (congrArg (fun x : NativeActualEndOnOpen T V => e x) he)).trans matrix.symm

#print axioms nativeD5PublishedCompletedOriginalAugmentSingleton_eq_matrix_iff_inverse
end HigherReconstruction.D5ActualAffine
end
