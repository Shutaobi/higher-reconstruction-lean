import D5ActualOriginalFirstSixFiniteOuterRing
import D5ActualOriginalCompletedSixFiniteOuterRing
import D5ActualCechPullbackFromAffineUnit

/-! Bind the actual same-bundle affine pullback units to the actual
same covers and computed section-ring squares. The affine module
base-change hypothesis is explicit: this construction does not
prove that an arbitrary bundle on the new scheme is the pullback
of the chosen original one. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Affine
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open GenericDoubleRoot Weyl Singular
open HROriginalSecondSixthGlue HROriginalKMSixArcGlued HROriginalKMSixArcToOld
open HROriginalKMSixArcContraction HROriginalKMSixCompletedGlued HROriginalKMSixCompletedToArc
open HROriginalKMSixCompletedContraction HROriginalKMOriginalArcChartCompletedRings
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

def nativeD5FirstSixCechPullbackFromAffineUnit
    (T₀ : (literalSixChartScheme K).Modules) (T₁ : (originalSixArcGlued K c).Modules)
    (η : NativeActualRelativeSectionUnit (originalSixArcToOld K c) T₀ T₁)
    (hη : ∀ s : Finset (Fin 6), s.Nonempty → η.IsActualAffineBaseChange
      (nativeAtlasFiniteIntersection (nativeD5OriginalSixOrderedAtlas K) s)) :
    letI := originalWireArcDiskAlgebra c
    NativeActualCechPullbackData (originalSixArcToOld K c) (nativeD5OriginalSixOrderedAtlas K) T₀ T₁
      (nativeActualContractionGammaHom (nativeD5SixToActualCartan K))
      (nativeActualContractionGammaHom (nativeD5SixArcToActualDisk K c i hi)) := by
  letI := originalWireArcDiskAlgebra c
  exact NativeActualCechPullbackData.ofAffineUnit η hη
    (nativeD5FirstArcSixFiniteOuterRingSquare K c i hi)

def nativeD5CompletedSixCechPullbackFromAffineUnit
    (T₁ : (originalSixArcGlued K c).Modules) (T₂ : (originalSixCompletedGlued K c i hi).Modules)
    (η : NativeActualRelativeSectionUnit (originalSixCompletedToArc K c i hi) T₁ T₂)
    (hη : ∀ s : Finset (Fin 6), s.Nonempty → η.IsActualAffineBaseChange
      (nativeAtlasFiniteIntersection (nativeD5ArcSixOrderedAtlas K c) s)) :
    letI := completedOriginalTargetAlgebra c
    NativeActualCechPullbackData (originalSixCompletedToArc K c i hi) (nativeD5ArcSixOrderedAtlas K c) T₁ T₂
      (nativeActualContractionGammaHom (originalSixArcContraction K c i hi))
      (nativeActualContractionGammaHom (originalSixCompletedContraction K c i hi)) := by
  letI := completedOriginalTargetAlgebra c
  exact NativeActualCechPullbackData.ofAffineUnit η hη
    (nativeD5CompletedSixFiniteOuterRingSquare K c i hi)

#print axioms nativeD5FirstSixCechPullbackFromAffineUnit
#print axioms nativeD5CompletedSixCechPullbackFromAffineUnit
end HigherReconstruction.D5ActualAffine
end
