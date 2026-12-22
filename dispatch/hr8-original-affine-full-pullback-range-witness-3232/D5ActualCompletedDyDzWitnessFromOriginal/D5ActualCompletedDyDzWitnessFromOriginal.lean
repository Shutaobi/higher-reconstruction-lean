import D5ActualPrincipalWitnessFromFullPullback
import D5ActualCompletedFullSectionPrincipalBaseChange
import D5ActualOriginalOffSectionAffineCoordinates

/-! The verified affine-to-completed base-change fixes exactly
the dy,dz denominators of the marked regular pair. A full original
inverse principal chart, not just a local section, is the input. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HigherReconstruction.D5Contact.Formal.Geometry
open HigherReconstruction.D5Contact.Formal.Geometry.Affine
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMPrincipalRingScheme
open HROriginalKMSixArcGlued HROriginalKMSixArcContraction
open HROriginalKMSixCompletedGlued HROriginalKMSixCompletedToArc HROriginalKMSixCompletedContraction
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

theorem nativeD5CompletedPrincipalWitness_of_original_fullSection
    (a : Surface c)
    (s : Spec (CommRingCat.of (Localization.Away a)) ⟶ originalSixArcGlued K c)
    (old : IsPullback s (𝟙 _) (originalSixArcContraction K c i hi)
      (nativeSpecPrincipalImmersion (CommRingCat.of (Surface c)) a)) :
    Nonempty (NativeActualContractionPrincipalWitness
      (originalSixCompletedContraction K c i hi) (morphism c a)) := by
  obtain ⟨k, _, h⟩ := nativeD5Completed_fullSection_on_actual_principal K c i hi a s old
  exact ⟨NativeActualContractionPrincipalWitness.from_fullPullback
    (originalSixCompletedContraction K c i hi) (morphism c a) k h⟩

theorem nativeD5CompletedDyWitness_of_original_fullSection
    (s : Spec (CommRingCat.of (Localization.Away (offSectionDy c))) ⟶ originalSixArcGlued K c)
    (old : IsPullback s (𝟙 _) (originalSixArcContraction K c i hi)
      (nativeSpecPrincipalImmersion (CommRingCat.of (Surface c)) (offSectionDy c))) :
    Nonempty (NativeActualContractionPrincipalWitness
      (originalSixCompletedContraction K c i hi) (Local.dy c)) :=
  (morphism_offSectionDy c) ▸ nativeD5CompletedPrincipalWitness_of_original_fullSection
    K c i hi (offSectionDy c) s old

theorem nativeD5CompletedDzWitness_of_original_fullSection
    (s : Spec (CommRingCat.of (Localization.Away (offSectionDz c))) ⟶ originalSixArcGlued K c)
    (old : IsPullback s (𝟙 _) (originalSixArcContraction K c i hi)
      (nativeSpecPrincipalImmersion (CommRingCat.of (Surface c)) (offSectionDz c))) :
    Nonempty (NativeActualContractionPrincipalWitness
      (originalSixCompletedContraction K c i hi) (Local.dz c)) :=
  (morphism_offSectionDz c) ▸ nativeD5CompletedPrincipalWitness_of_original_fullSection
    K c i hi (offSectionDz c) s old

#print axioms nativeD5CompletedPrincipalWitness_of_original_fullSection
#print axioms nativeD5CompletedDyWitness_of_original_fullSection
#print axioms nativeD5CompletedDzWitness_of_original_fullSection
end HigherReconstruction.D5ActualAffine
end
