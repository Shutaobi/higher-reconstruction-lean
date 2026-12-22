import D5ActualOriginalSixCompletedPointedMarkRead
import D5ActualOriginalSixCompletedPointedActualFlat
import D5ActualTransportOriginalMarkedMaps
import D5ActualTransportOriginalPointwiseFrames

/-! The pointed End map acts on the chosen old sheaf U via the
given exact old scheme identification. The old frames and free
vertex come from that U by explicit transport; an independent
frame or independently labelled vertex on the native model is
not input. The actual affine pullback and augmentation hypotheses
are the same ones in the verified two-stage endpoint. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Affine
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue HROriginalKMSixArcGlued HROriginalKMSixArcToOld
open HROriginalKMSixCompletedGlued HROriginalKMSixCompletedToArc
open HROriginalKMActualOriginalCompletionFlat
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

theorem nativeD5OriginalSixCompletedPointed_reads_chosen_original_mark
    {X : Scheme.{u}} (ε : literalSixChartScheme K ≅ X) (U : X.Modules)
    (frames : NativeActualTPointwiseSplit U (⊤ : X.Opens))
    (T₁ : (originalSixArcGlued K c).Modules)
    (T₂ : (originalSixCompletedGlued K c i hi).Modules)
    (η₁ : NativeActualRelativeSectionUnit (originalSixArcToOld K c)
      ((nativeActualBundleTransportAlongIso ε).obj U) T₁)
    (η₂ : NativeActualRelativeSectionUnit (originalSixCompletedToArc K c i hi) T₁ T₂)
    (aff₁ : η₁.AffineLocalTensorInput) (aff₂ : η₂.AffineLocalTensorInput)
    (point₁ : ∀ a, NativeActualTPointwiseSplit T₁ (nativeD5ArcSixOrderedAtlas K c a))
    (point₂ : ∀ a, NativeActualTPointwiseSplit T₂ (nativeD5CompletedSixOrderedAtlas K c i hi a))
    (augmented : nativeActualOriginalAugmentedRow
      (nativeD5OriginalSixLocalizedFaces K ((nativeActualBundleTransportAlongIso ε).obj U)
        (nativeD5OriginalTransportedBundle_pointwiseSix K ε frames))
      (nativeActualContractionGammaHom (nativeD5SixToActualCartan K)))
    (j : nativeStructureModule X ⟶ U) (p : U ⟶ nativeStructureModule X)
    (e₀ : End U) (split : j ≫ p = 𝟙 _) (mark : p ≫ j = e₀) :
    let F := nativeActualBundleTransportAlongIso ε
    let point₀ := nativeD5OriginalTransportedBundle_pointwiseSix K ε frames
    let pointed := nativeD5OriginalSixActualCompletedPointed_of_actualFlat K c i hi (F.obj U) T₁ T₂
      η₁ η₂ aff₁ aff₂ point₀ point₁ point₂ augmented
    let j₁ := η₁.pulledUnitInclusion (nativeActualTransportOriginalInclusion ε j)
    let j₂ := η₂.pulledUnitInclusion j₁
    ∃ (p₁ : T₁ ⟶ nativeStructureModule (originalSixArcGlued K c))
      (p₂ : T₂ ⟶ nativeStructureModule (originalSixCompletedGlued K c i hi)),
      j₁ ≫ p₁ = 𝟙 _ ∧ j₂ ≫ p₂ = 𝟙 _ ∧ p₂ ≫ j₂ = pointed.choose (F.map e₀) := by
  let F := nativeActualBundleTransportAlongIso ε
  let point₀ := nativeD5OriginalTransportedBundle_pointwiseSix K ε frames
  exact nativeD5OriginalSixActualCompletedPointed_reads_original_mark K c i hi (F.obj U) T₁ T₂
    η₁ η₂ aff₁ aff₂ point₀ point₁ point₂ augmented (actualOriginalSurfaceCompletionFlat c)
    (nativeActualTransportOriginalInclusion ε j) (nativeActualTransportOriginalProjection ε p)
    (F.map e₀) (nativeActualTransportOriginal_split_reads ε j p split)
    (nativeActualTransportOriginal_mark_reads ε j p e₀ mark)

#print axioms nativeD5OriginalSixCompletedPointed_reads_chosen_original_mark
end HigherReconstruction.D5ActualAffine
end
