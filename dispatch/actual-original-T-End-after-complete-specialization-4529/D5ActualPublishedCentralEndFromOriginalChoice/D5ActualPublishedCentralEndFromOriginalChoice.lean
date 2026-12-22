import D5ActualPublishedSameBundleCentralEndSpecialization
import D5ActualPublishedCompletedAugmentedOriginalChoice
import D5ActualPublishedCompletedTimeOnCech

/-! The same original chosen bundle gives the actual time-zero End
specialization in the independent published completion. Both the
completed augmentation and time regularity now come from the earlier
proved interfaces. The remaining genuine originating tilting row
and the actual affine pullback units are explicit. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HROriginalSecondSixthGlue HROriginalKMSixArcGlued HROriginalKMSixArcToOld HROriginalKMSixCompletedToArc
open HROriginalPublishedIndependentCompleted HROriginalPublishedCentralCut Moment.Transfer.GeometryMap.Reduction
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

set_option maxHeartbeats 400000 in
theorem nativeD5PublishedCentralEndSpecialization_from_originalChoice
    (T₀ : (literalSixChartScheme K).Modules)
    (T₁ : (originalSixArcGlued K c).Modules)
    (T₂ : (publishedIndependentCompleted K c i hi).Modules)
    (T' : (publishedCompletedCentralSurface K c i hi).Modules)
    (η₁ : NativeActualRelativeSectionUnit (originalSixArcToOld K c) T₀ T₁)
    (η₂ : NativeActualRelativeSectionUnit (originalSixCompletedToArc K c i hi) T₁
      (nativeD5PublishedBundleAsNative K c i hi T₂))
    (aff₁ : η₁.AffineLocalTensorInput) (aff₂ : η₂.AffineLocalTensorInput)
    (point₀ : ∀ a, NativeActualTPointwiseSplit T₀ (nativeD5OriginalSixOrderedAtlas K a))
    (point₁ : ∀ a, NativeActualTPointwiseSplit T₁ (nativeD5ArcSixOrderedAtlas K c a))
    (pointN : ∀ a, NativeActualTPointwiseSplit (nativeD5PublishedBundleAsNative K c i hi T₂)
      (nativeD5CompletedSixOrderedAtlas K c i hi a))
    (point₂ : ∀ a, NativeActualTPointwiseSplit T₂ (nativeD5PublishedCompletedOrderedAtlas K c i hi a))
    (point' : ∀ a, NativeActualTPointwiseSplit T' (nativeD5PublishedCentralOrderedAtlas K c i hi a))
    (η : NativeActualRelativeSectionUnit (publishedCompletedCentralSurface_toGraph K c i hi) T₂ T')
    (hη : ∀ (s : Finset (Fin 6)), s.Nonempty →
      η.IsActualAffineBaseChange (nativeAtlasFiniteIntersection (nativeD5PublishedCompletedOrderedAtlas K c i hi) s))
    (original : nativeActualOriginalAugmentedRow (nativeD5OriginalSixLocalizedFaces K T₀ point₀)
      (nativeActualContractionGammaHom (nativeD5SixToActualCartan K))) :
    let U := nativeD5PublishedCompletedOrderedAtlas K c i hi
    let V := nativeActualInverseAtlas (publishedCompletedCentralSurface_toGraph K c i hi) U
    let α := nativeD5PublishedCompletedGammaForTimeCut K c i hi
    let β := nativeD5PublishedCentralGamma K c i hi
    letI : Algebra (Local.BaseRing c) (centralRing K) := nativeD5PublishedCentralScalarAlgebra K c
    letI : Algebra (Local.BaseRing c) (End T₂) := nativeActualGlobalEndBaseAlgebra α T₂
    letI : Algebra (centralRing K) (End T') := nativeActualGlobalEndBaseAlgebra β T'
    letI : ∀ s, Algebra (Local.BaseRing c) (NativeActualCechEndSlot U T₂ s) := fun s =>
      nativeActualEndOnOpenBaseAlgebra α (nativeAtlasFiniteIntersection U s) T₂
    let C := nativeD5PublishedCentralSameBundleCech K c i hi T₂ T' η hη
    let P := nativeD5PublishedCompletedCechFaces K c i hi T₂ point₂
    ∃ cut : Time.MarkedSpecialization (Γ := End T₂) (Δ := End T') (timeMap c), ∀ x : End T₂,
      nativeActualCechOriginalAugmentation T' V β (cut.red x) =
        C.actualTimeCutZeroAlgHom P (nativeActualCechOriginalAugmentation T₂ U α x) := by
  have exactCompleted := nativeD5PublishedCompletedAugmented_from_originalChoice K c i hi
    T₀ T₁ T₂ η₁ η₂ aff₁ aff₂ point₀ point₁ pointN point₂ original
  exact nativeD5PublishedSameBundleCentralEndSpecialization K c i hi T₂ T' point₂ point' η hη exactCompleted
    ⟨nativeD5PublishedCompletedTime_regularInSameSlots K c i hi T₂ point₂ 1,
      nativeD5PublishedCompletedTime_regularInSameSlots K c i hi T₂ point₂ 2⟩

#print axioms nativeD5PublishedCentralEndSpecialization_from_originalChoice
end HigherReconstruction.D5ActualAffine
end
