import D5ActualIndependentOldCompletedEndOnGlobalSections
import D5ActualIndependentOldChosenBundleCompletedMark

/-! At the specified old free vertex, the same actual completed
projector controls both the action on Γ(T) and the pointed central
reduction. This is the original p₂≫j₂ from the actual pulled
splitting, not an independently chosen word in the completed ring. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMArcManuscriptCoordinates
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5ActualAffine
open GenericDoubleRoot Weyl Singular ChartLift Cech
open Moment.Transfer.GeometryMap.Reduction
open KMOverlap.UniversalSixth
open HROriginalKMIndependentOldRawAtlas HROriginalSecondSixthGlue
open HROriginalKMSixArcGlued HROriginalKMSixArcToOld
open HROriginalKMSixCompletedGlued HROriginalKMSixCompletedToArc HROriginalKMSixCompletedContraction
open scoped TensorProduct
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)
variable (U : (independentOldRawScheme K).Modules)
variable (T₁ : (originalSixArcGlued K c).Modules) (T₂ : (originalSixCompletedGlued K c i hi).Modules)
variable (η₁ : NativeActualRelativeSectionUnit (originalSixArcToOld K c) (nativeD5IndependentOldTransportedBundle K U) T₁)
variable (η₂ : NativeActualRelativeSectionUnit (originalSixCompletedToArc K c i hi) T₁ T₂)
variable (aff₁ : η₁.AffineLocalTensorInput) (aff₂ : η₂.AffineLocalTensorInput)
variable (point₁ : ∀ a, NativeActualTPointwiseSplit T₁ (nativeD5ArcSixOrderedAtlas K c a))
variable (point₂ : ∀ a, NativeActualTPointwiseSplit T₂ (nativeD5CompletedSixOrderedAtlas K c i hi a))
variable (frames : NativeActualTPointwiseSplit U (⊤ : (independentOldRawScheme K).Opens))
variable (augmented : nativeActualOriginalAugmentedRow
    (nativeD5OriginalSixLocalizedFaces K (nativeD5IndependentOldTransportedBundle K U)
      (nativeD5OriginalTransportedBundle_pointwiseSix K (nativeToIndependentOldRawIso K) frames))
    (nativeActualContractionGammaHom (nativeD5SixToActualCartan K)))
attribute [local instance] centralAlg surfaceAlg timeAlg completeAlg
attribute [local instance high] Algebra.toModule

set_option maxHeartbeats 600000 in
theorem nativeD5IndependentOldCompletedMark_reads_globalSections_and_centralReduction
    (j : nativeStructureModule (independentOldRawScheme K) ⟶ U)
    (p : U ⟶ nativeStructureModule (independentOldRawScheme K))
    (e₀ : End U) (split : j ≫ p = 𝟙 _) (mark : p ≫ j = e₀) :
    let point₀ := nativeD5OriginalTransportedBundle_pointwiseSix K (nativeToIndependentOldRawIso K) frames
    letI aU : Algebra (Ambient K) (End U) :=
      originalWireEndManuscriptAmbientAlgebra i (independentOldRawWireProjection K) U
    letI : Module (Ambient K) (End U) := @Algebra.toModule (Ambient K) (End U) _ _ aU
    letI : Algebra (Local.BaseRing c) (End T₂) := nativeActualGlobalEndBaseAlgebra
      (nativeActualContractionGammaHom (originalSixCompletedContraction K c i hi)) T₂
    let a := nativeD5IndependentOldChosenBundleCompletedEndHom K c i hi U T₁ T₂ η₁ η₂ aff₁ aff₂
      (point₀ := point₀) (point₁ := point₁) (point₂ := point₂) augmented
    let q := nativeD5IndependentOldChosenBundleCompletedPointed K c i hi U T₁ T₂ η₁ η₂ aff₁ aff₂
      (point₀ := point₀) (point₁ := point₁) (point₂ := point₂) augmented
    let η := nativeD5IndependentOldCompletedSectionUnit K c U T₁ η₁ i hi T₂ η₂
    let j₁ := η₁.pulledUnitInclusion (nativeActualTransportOriginalInclusion (nativeToIndependentOldRawIso K) j)
    let j₂ := η₂.pulledUnitInclusion j₁
    let W := (⊤ : (independentOldRawScheme K).Opens)
    let V := (⊤ : (originalSixCompletedGlued K c i hi).Opens)
    ∃ (p₁ : T₁ ⟶ nativeStructureModule (originalSixArcGlued K c))
      (p₂ : T₂ ⟶ nativeStructureModule (originalSixCompletedGlued K c i hi)),
      j₁ ≫ p₁ = 𝟙 _ ∧ j₂ ≫ p₂ = 𝟙 _ ∧ p₂ ≫ j₂ = a e₀ ∧
      (∀ x : chartSections W U,
        j₂.val.app (op V) (p₂.val.app (op V) (η.nat.app (op W) x)) =
          η.nat.app (op W) (j.val.app (op W) (p.val.app (op W) x))) ∧
      q.reduction.red (p₂ ≫ j₂) = (1 : centralRing K) ⊗ₜ[Ambient K] e₀ := by
  let point₀ := nativeD5OriginalTransportedBundle_pointwiseSix K (nativeToIndependentOldRawIso K) frames
  letI aU : Algebra (Ambient K) (End U) :=
    originalWireEndManuscriptAmbientAlgebra i (independentOldRawWireProjection K) U
  letI : Module (Ambient K) (End U) := @Algebra.toModule (Ambient K) (End U) _ _ aU
  letI : Algebra (Local.BaseRing c) (End T₂) := nativeActualGlobalEndBaseAlgebra
    (nativeActualContractionGammaHom (originalSixCompletedContraction K c i hi)) T₂
  let q := nativeD5IndependentOldChosenBundleCompletedPointed K c i hi U T₁ T₂ η₁ η₂ aff₁ aff₂
    (point₀ := point₀) (point₁ := point₁) (point₂ := point₂) augmented
  obtain ⟨p₁,p₂,h₁,h₂,h₃⟩ := nativeD5IndependentOldChosenBundleCompletedMark K c i hi U T₁ T₂ η₁ η₂ aff₁ aff₂
    (point₁ := point₁) (point₂ := point₂) (frames := frames) augmented j p e₀ split mark
  let a := nativeD5IndependentOldChosenBundleCompletedEndHom K c i hi U T₁ T₂ η₁ η₂ aff₁ aff₂
    (point₀ := point₀) (point₁ := point₁) (point₂ := point₂) augmented
  let η := nativeD5IndependentOldCompletedSectionUnit K c U T₁ η₁ i hi T₂ η₂
  let j₂ := η₂.pulledUnitInclusion (η₁.pulledUnitInclusion
    (nativeActualTransportOriginalInclusion (nativeToIndependentOldRawIso K) j))
  have exactMark : p₂ ≫ j₂ = a e₀ := h₃
  refine ⟨p₁,p₂,h₁,h₂,exactMark, ?_, ?_⟩
  · intro x
    have h := nativeD5IndependentOldCompletedEnd_acts_on_original_globalSections K c i hi U T₁ T₂ η₁ η₂ aff₁ aff₂
      (point₀ := point₀) (point₁ := point₁) (point₂ := point₂) augmented e₀ x
    let W := (⊤ : (independentOldRawScheme K).Opens)
    change evalLinear ⊤ T₂ (a e₀) (η.nat.app (op W) x) =
      η.nat.app (op W) (evalLinear W U e₀ x) at h
    change evalLinear ⊤ T₂ (p₂ ≫ j₂) (η.nat.app (op W) x) =
      η.nat.app (op W) (evalLinear W U (p ≫ j) x)
    rw [exactMark, mark]
    exact h
  · change q.reduction.red (p₂ ≫ j₂) = _
    rw [exactMark]
    exact q.original e₀

#print axioms nativeD5IndependentOldCompletedMark_reads_globalSections_and_centralReduction
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMArcManuscriptCoordinates
end
