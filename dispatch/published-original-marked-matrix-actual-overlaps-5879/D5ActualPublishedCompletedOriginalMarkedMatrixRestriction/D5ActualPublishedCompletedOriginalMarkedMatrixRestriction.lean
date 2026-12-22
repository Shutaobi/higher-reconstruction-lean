import D5ActualPublishedCompletedOriginalMarkedMatrixOnInverseFace
import D5ActualRelativePullbackProjectionFace

/-! The actual pulled marked matrix preserves every restriction between
the original nonempty inverse faces on the published completed object.
This uses the original two structure-presheaf maps and the same
sheaf inclusion, and reads arbitrary sections on the larger face. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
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

theorem nativeD5PublishedCompletedOriginalMarkedMatrixOnInverseFace_restricts
    (j₀ : nativeStructureModule (literalSixChartScheme K) ⟶ T₀)
    (p₀ : T₀ ⟶ nativeStructureModule (literalSixChartScheme K))
    {s t : Finset (Fin 6)} (hs : s.Nonempty) (ht : t.Nonempty) (h : s ⊆ t)
    (z : chartSections (nativeD5PublishedCompletedOriginalInverseFace K c i hi s) T) :
    let U' := nativeD5PublishedCompletedOriginalInverseFace K c i hi s
    let V' := nativeD5PublishedCompletedOriginalInverseFace K c i hi t
    let h' := nativeD5PublishedCompletedOriginalInverseFace_le K c i hi h
    let E := nativeD5PublishedCompletedOriginalMarkedMatrixOnInverseFace K c i hi T₀ T₁ T η₁ η₂ aff₁ aff₂ j₀ p₀
    E t ht (nativeActualSectionsRestriction U' V' h' T z) =
      nativeActualSectionsRestriction U' V' h' T (E s hs z) := by
  let U := nativeAtlasFiniteIntersection (nativeD5OriginalSixOrderedAtlas K) s
  let V := nativeAtlasFiniteIntersection (nativeD5OriginalSixOrderedAtlas K) t
  let U' := nativeD5PublishedCompletedOriginalInverseFace K c i hi s
  let V' := nativeD5PublishedCompletedOriginalInverseFace K c i hi t
  let h' := nativeD5PublishedCompletedOriginalInverseFace_le K c i hi h
  let η := nativeD5PublishedCompletedOriginalSectionUnit K c i hi T₀ T₁ T η₁ η₂
  let bU := nativeD5PublishedCompletedOriginalSectionUnit_on_nonemptyFace K c i hi T₀ T₁ T η₁ η₂ aff₁ aff₂ s hs
  let bV := nativeD5PublishedCompletedOriginalSectionUnit_on_nonemptyFace K c i hi T₀ T₁ T η₁ η₂ aff₁ aff₂ t ht
  let j' := η.pulledUnitInclusion j₀
  let pU := η.pulledProjectionOnAffine U bU p₀
  have hp := η.pulledProjectionOnAffine_face U V
    (nativeAtlasFiniteIntersection_subset (nativeD5OriginalSixOrderedAtlas K) h) h' bU bV p₀ z
  calc
    _ = j'.val.app (op V') (nativeActualOpenRingRestriction U' V' h' (pU z)) :=
      congrArg (fun r : chartRing V' => j'.val.app (op V') r) hp
    _ = _ := PresheafOfModules.naturality_apply j'.val (homOfLE h').op (pU z)

#print axioms nativeD5PublishedCompletedOriginalMarkedMatrixOnInverseFace_restricts
end HigherReconstruction.D5ActualAffine
end
