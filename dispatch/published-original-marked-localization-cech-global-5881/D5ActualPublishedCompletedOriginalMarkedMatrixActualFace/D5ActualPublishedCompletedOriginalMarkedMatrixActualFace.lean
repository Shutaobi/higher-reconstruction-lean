import D5ActualPublishedCompletedOriginalMarkedMatrixRestriction
import D5ActualPublishedCompletedOriginalSurfaceGamma
import D5ActualPublishedCompletedCechFaces
import D5ActualEndFaceOpenCongrOfSectionReads

/-! Move the actual same-original marked matrix by the literal equality
of opens into the existing published completed Čech diagram. Its actual
localization face then reads exactly the marked matrix of the overlap. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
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

def nativeD5PublishedCompletedOriginalMarkedMatrixOnFace (s : Finset (Fin 6)) (hs : s.Nonempty) :
    NativeActualCechEndSlot (nativeD5PublishedCompletedOrderedAtlas K c i hi) T s :=
  nativeActualEndOpenAlgebraCongr (nativeD5PublishedCompletedOriginalSurfaceGamma K c i hi) T
    (nativeD5PublishedCompletedOriginalFiniteFace_actualInverse K c i hi s)
    (nativeD5PublishedCompletedOriginalMarkedMatrixOnInverseFace K c i hi T₀ T₁ T η₁ η₂ aff₁ aff₂ j₀ p₀ s hs)

theorem nativeD5PublishedCompletedOriginalMarkedMatrix_actual_face
    (point : ∀ a, NativeActualTPointwiseSplit T (nativeD5PublishedCompletedOrderedAtlas K c i hi a))
    {s t : Finset (Fin 6)} (hs : s.Nonempty) (ht : t.Nonempty) (h : s ⊆ t) :
    let P := nativeD5PublishedCompletedCechFaces K c i hi T point
    let E := nativeD5PublishedCompletedOriginalMarkedMatrixOnFace K c i hi T₀ T₁ T η₁ η₂ aff₁ aff₂ j₀ p₀
    (P.face hs h).map (E s hs) = E t ht := by
  let P := nativeD5PublishedCompletedCechFaces K c i hi T point
  let E := nativeD5PublishedCompletedOriginalMarkedMatrixOnInverseFace K c i hi T₀ T₁ T η₁ η₂ aff₁ aff₂ j₀ p₀
  exact nativeActualEndFace_map_openCongr_of_sectionReads (nativeD5PublishedCompletedOriginalSurfaceGamma K c i hi) T
    (nativeD5PublishedCompletedOriginalInverseFace_le K c i hi h)
    (nativeAtlasFiniteIntersection_subset (nativeD5PublishedCompletedOrderedAtlas K c i hi) h)
    (nativeD5PublishedCompletedOriginalFiniteFace_actualInverse K c i hi s)
    (nativeD5PublishedCompletedOriginalFiniteFace_actualInverse K c i hi t)
    (P.denominators hs h) (P.ringLoc hs h) (P.modLoc hs h) (P.face hs h)
    (E s hs) (E t ht)
    (nativeD5PublishedCompletedOriginalMarkedMatrixOnInverseFace_restricts K c i hi T₀ T₁ T η₁ η₂ aff₁ aff₂ j₀ p₀ hs ht h)

#print axioms nativeD5PublishedCompletedOriginalMarkedMatrixOnFace
#print axioms nativeD5PublishedCompletedOriginalMarkedMatrix_actual_face
end HigherReconstruction.D5ActualAffine
end
