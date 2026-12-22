import D5ActualOriginalSixCechFromAffineUnits
import D5ActualOriginalSixLocalizedFaces
import D5ActualPulledMarkedFromFrameCover

/-! The second pullback carries the same first-arc split free
summand through the actual completed six inverse opens. In
particular the completed projection is not another marking. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Affine
open HigherReconstruction.D5Contact.Formal.Geometry
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMSixArcGlued HROriginalKMSixArcContraction
open HROriginalKMSixCompletedGlued HROriginalKMSixCompletedToArc HROriginalKMSixCompletedContraction
open HROriginalKMOriginalArcChartCompletedRings HROriginalKMSixChartSurfaceRingDiagram
open HROriginalKMSixArcPairPrincipal
open scoped TensorProduct
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

theorem nativeD5CompletedSix_pulledOriginalMark
    {T₁ : (originalSixArcGlued K c).Modules} {T₂ : (originalSixCompletedGlued K c i hi).Modules}
    (η : NativeActualRelativeSectionUnit (originalSixCompletedToArc K c i hi) T₁ T₂)
    (h : ∀ s : Finset (Fin 6), s.Nonempty → η.IsActualAffineBaseChange
      (nativeAtlasFiniteIntersection (nativeD5ArcSixOrderedAtlas K c) s))
    (point : ∀ a, NativeActualTPointwiseSplit T₂ (nativeD5CompletedSixOrderedAtlas K c i hi a)) :
    letI := completedOriginalTargetAlgebra c
    ∀ {P : NativeActualCechLocalizedFaces (nativeD5ArcSixOrderedAtlas K c) T₁}
      (H : NativeActualGlobalHZeroWithRead (nativeD5CompletedSixCechPullbackFromAffineUnit K c i hi T₁ T₂ η h) P)
      (j : nativeStructureModule (originalSixArcGlued K c) ⟶ T₁)
      (p : T₁ ⟶ nativeStructureModule (originalSixArcGlued K c))
      (e : End T₁) (_split : j ≫ p = 𝟙 _) (_mark : p ≫ j = e),
      letI : Algebra (Surface c) (End T₁) :=
        nativeActualGlobalEndBaseAlgebra (nativeActualContractionGammaHom (originalSixArcContraction K c i hi)) T₁
      ∃ p' : T₂ ⟶ nativeStructureModule (originalSixCompletedGlued K c i hi),
        η.pulledUnitInclusion j ≫ p' = 𝟙 _ ∧
        p' ≫ η.pulledUnitInclusion j = H.ringIso ((1 : Local.BaseRing c) ⊗ₜ[Surface c] e) := by
  letI := completedOriginalTargetAlgebra c
  intro P H j p e split mark
  let R := fun a : Fin 6 => CommRingCat.of
    (secondCompletedArcTensor c (originalSixSurfaceWhole K (nativeD5SixChartIndex a)) i hi)
  let κ : ∀ a : Fin 6, Spec (R a) ⟶ originalSixCompletedGlued K c i hi :=
    fun a => originalSixCompletedIncl K c i hi (nativeD5SixChartIndex a)
  letI : ∀ a, IsOpenImmersion (κ a) := fun a => originalSixCompletedIncl_open K c i hi (nativeD5SixChartIndex a)
  exact NativeActualGlobalHZeroWithRead.pulledOriginalProjection_of_pointwiseInverseCover η h
    (nativeD5CompletedSixFiniteOuterRingSquare K c i hi) H (nativeD5ArcSixOrderedAtlas_cover K c)
    (nativeD5CompletedSixOrderedAtlas K c i hi) (funext (nativeD5CompletedSixOrderedAtlas_inverse K c i hi)) R κ
    (fun _ => rfl) point j p e split mark

#print axioms nativeD5CompletedSix_pulledOriginalMark
end HigherReconstruction.D5ActualAffine
end
