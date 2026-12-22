import D5ActualOriginalSixTwoStageAffineUnitFace
import D5ActualRelativePullbackProjectionAffine

/-! Pull the original p₀ to a genuine completed nonempty face using
the composite of the very same two section units. The resulting
linear functional has the literal composite structure-ring coefficient. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue HROriginalKMSixArcGlued HROriginalKMSixArcToOld
open HROriginalKMSixCompletedGlued HROriginalKMSixCompletedToArc
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)
variable (T₀ : (literalSixChartScheme K).Modules) (T₁ : (originalSixArcGlued K c).Modules)
variable (T₂ : (originalSixCompletedGlued K c i hi).Modules)
variable (η₁ : NativeActualRelativeSectionUnit (originalSixArcToOld K c) T₀ T₁)
variable (η₂ : NativeActualRelativeSectionUnit (originalSixCompletedToArc K c i hi) T₁ T₂)
variable (aff₁ : η₁.AffineLocalTensorInput) (aff₂ : η₂.AffineLocalTensorInput)

def nativeD5OriginalSixTwoStage_originalProjectionOnFace
    (p₀ : T₀ ⟶ nativeStructureModule (literalSixChartScheme K)) (s : Finset (Fin 6)) (hs : s.Nonempty) :=
  (η₁.alongComposite η₂).pulledProjectionOnAffine
    (nativeAtlasFiniteIntersection (nativeD5OriginalSixOrderedAtlas K) s)
    (nativeD5OriginalSixTwoStage_affineUnit_on_nonemptyFace K c i hi T₀ T₁ T₂ η₁ η₂ aff₁ aff₂ s hs) p₀

theorem nativeD5OriginalSixTwoStage_originalProjectionOnFace_reads
    (p₀ : T₀ ⟶ nativeStructureModule (literalSixChartScheme K)) (s : Finset (Fin 6)) (hs : s.Nonempty)
    (x : chartSections (nativeAtlasFiniteIntersection (nativeD5OriginalSixOrderedAtlas K) s) T₀) :
    let W := nativeAtlasFiniteIntersection (nativeD5OriginalSixOrderedAtlas K) s
    let V := originalSixArcToOld K c ⁻¹ᵁ W
    let q := nativeD5OriginalSixTwoStage_originalProjectionOnFace K c i hi T₀ T₁ T₂ η₁ η₂ aff₁ aff₂ p₀ s hs
    q (η₂.nat.app (op V) (η₁.nat.app (op W) x)) =
      ((originalSixCompletedToArc K c i hi).app V).hom
        (((originalSixArcToOld K c).app W).hom (p₀.val.app (op W) x)) :=
  (η₁.alongComposite η₂).pulledProjectionOnAffine_reads
    (nativeAtlasFiniteIntersection (nativeD5OriginalSixOrderedAtlas K) s)
    (nativeD5OriginalSixTwoStage_affineUnit_on_nonemptyFace K c i hi T₀ T₁ T₂ η₁ η₂ aff₁ aff₂ s hs) p₀ x

#print axioms nativeD5OriginalSixTwoStage_originalProjectionOnFace
#print axioms nativeD5OriginalSixTwoStage_originalProjectionOnFace_reads
end HigherReconstruction.D5ActualAffine
end
