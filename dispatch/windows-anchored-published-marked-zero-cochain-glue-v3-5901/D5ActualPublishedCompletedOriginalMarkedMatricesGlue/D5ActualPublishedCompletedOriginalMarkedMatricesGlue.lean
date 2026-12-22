import D5ActualPublishedCompletedOriginalMarkedZeroCochain
import D5ActualPublishedCompletedV2USixthWholeOriginalEqualizer

/-! Glue exactly the checked local matrices of the original free
summand with the proved whole-six δ₀ equalizer. In particular their
two original mixed restrictions read this same glued global End. -/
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

theorem nativeD5PublishedCompletedOriginalMarkedMatrices_glue
    (point : ∀ a, NativeActualTPointwiseSplit T (nativeD5PublishedCompletedOrderedAtlas K c i hi a)) :
    let A := nativeD5PublishedCompletedOrderedAtlas K c i hi
    let a := nativeD5PublishedCompletedOriginalSurfaceGamma K c i hi
    let v := nativeD5PublishedCompletedOriginalMarkedZeroCochain K c i hi T₀ T₁ T η₁ η₂ aff₁ aff₂ j₀ p₀
    ∃! f : End T, nativeActualCechOriginalAugmentation T A a f = v ∧
      ∀ b, nativeD5PublishedCompletedV2USixth_originalSurface_endFace K c i hi T point b
          (v (nativeD5PublishedCompletedMixedZeroSlot b)) =
        evalLinear (nativeD5PublishedCompletedMixedOpen K c i hi nativeD5PublishedCompletedMixedPair) T f :=
  nativeD5PublishedCompletedV2USixth_wholeOriginal_closed_reads K c i hi T point
    (nativeD5PublishedCompletedOriginalMarkedZeroCochain K c i hi T₀ T₁ T η₁ η₂ aff₁ aff₂ j₀ p₀)
    (nativeD5PublishedCompletedOriginalMarkedZeroCochain_closed K c i hi T₀ T₁ T η₁ η₂ aff₁ aff₂ j₀ p₀ point)

#print axioms nativeD5PublishedCompletedOriginalMarkedMatrices_glue
end HigherReconstruction.D5ActualAffine
end
