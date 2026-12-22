import D5ActualPublishedCompletedOriginalCompositeAffineUnit
import D5ActualRelativePullbackProjectionAffine

/-! The marked local End on the actual published inverse face is the
same original inclusion followed after the unique scalar pull of p₀.
No local matrix frame or unrelated marking is introduced. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue HROriginalKMSixArcGlued HROriginalKMSixArcToOld
open HROriginalKMSixCompletedToArc HROriginalPublishedIndependentCompleted
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

abbrev nativeD5PublishedCompletedOriginalInverseFace (s : Finset (Fin 6)) :
    (publishedIndependentCompleted K c i hi).Opens :=
  nativeD5PublishedCompletedToOriginalSix K c i hi ⁻¹ᵁ
    nativeAtlasFiniteIntersection (nativeD5OriginalSixOrderedAtlas K) s

theorem nativeD5PublishedCompletedOriginalInverseFace_le {s t : Finset (Fin 6)} (h : s ⊆ t) :
    nativeD5PublishedCompletedOriginalInverseFace K c i hi t ≤
      nativeD5PublishedCompletedOriginalInverseFace K c i hi s := by
  intro x hx
  exact (nativeAtlasFiniteIntersection_subset (nativeD5OriginalSixOrderedAtlas K) h) hx

variable (T₀ : (literalSixChartScheme K).Modules) (T₁ : (originalSixArcGlued K c).Modules)
variable (T : (publishedIndependentCompleted K c i hi).Modules)
variable (η₁ : NativeActualRelativeSectionUnit (originalSixArcToOld K c) T₀ T₁)
variable (η₂ : NativeActualRelativeSectionUnit (originalSixCompletedToArc K c i hi) T₁
  (nativeD5PublishedBundleAsNative K c i hi T))
variable (aff₁ : η₁.AffineLocalTensorInput) (aff₂ : η₂.AffineLocalTensorInput)

def nativeD5PublishedCompletedOriginalMarkedMatrixOnInverseFace
    (j₀ : nativeStructureModule (literalSixChartScheme K) ⟶ T₀)
    (p₀ : T₀ ⟶ nativeStructureModule (literalSixChartScheme K))
    (s : Finset (Fin 6)) (hs : s.Nonempty) :
    NativeActualEndOnOpen T (nativeD5PublishedCompletedOriginalInverseFace K c i hi s) :=
  let η := nativeD5PublishedCompletedOriginalSectionUnit K c i hi T₀ T₁ T η₁ η₂
  let W := nativeAtlasFiniteIntersection (nativeD5OriginalSixOrderedAtlas K) s
  let V := nativeD5PublishedCompletedOriginalInverseFace K c i hi s
  let h := nativeD5PublishedCompletedOriginalSectionUnit_on_nonemptyFace K c i hi T₀ T₁ T η₁ η₂ aff₁ aff₂ s hs
  ((η.pulledUnitInclusion j₀).val.app (op V)).hom.comp (η.pulledProjectionOnAffine W h p₀)

#print axioms nativeD5PublishedCompletedOriginalInverseFace_le
#print axioms nativeD5PublishedCompletedOriginalMarkedMatrixOnInverseFace
end HigherReconstruction.D5ActualAffine
end
