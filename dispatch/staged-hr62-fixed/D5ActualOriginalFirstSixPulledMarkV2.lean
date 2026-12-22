import D5ActualOriginalSixCechFromAffineUnits
import D5ActualOriginalSixLocalizedFaces
import D5ActualPulledMarkedFromFrameCover

/-! The actual old j,p,e₀ on the first native arc scheme. The pointwise
locality is on the existing six affine charts of the true inverse
atlas. This proves existence of the pullback projection, not a selected
independent splitting on the arc model. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Affine
open HigherReconstruction.D5Contact.Formal.GenericDoubleRoot
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue HROriginalKMSixArcGlued HROriginalKMSixArcToOld
open HROriginalKMOriginalArcChartCompletedRings HROriginalKMSixChartSurfaceRingDiagram HROriginalKMOriginalCartanBase
open HROriginalKMSixArcPairPrincipal
open scoped TensorProduct
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

theorem nativeD5FirstSix_pulledOriginalMark
    {T₀ : (literalSixChartScheme K).Modules} {T₁ : (originalSixArcGlued K c).Modules}
    (η : NativeActualRelativeSectionUnit (originalSixArcToOld K c) T₀ T₁)
    (h : ∀ s : Finset (Fin 6), s.Nonempty → η.IsActualAffineBaseChange
      (nativeAtlasFiniteIntersection (nativeD5OriginalSixOrderedAtlas K) s))
    (point : ∀ a, NativeActualTPointwiseSplit T₁ (nativeD5ArcSixOrderedAtlas K c a)) :
    letI := originalWireArcDiskAlgebra c
    ∀ {P : NativeActualCechLocalizedFaces (nativeD5OriginalSixOrderedAtlas K) T₀}
      (H : NativeActualGlobalHZeroWithRead (nativeD5FirstSixCechPullbackFromAffineUnit K c i hi T₀ T₁ η h) P)
      (j : nativeStructureModule (literalSixChartScheme K) ⟶ T₀)
      (p : T₀ ⟶ nativeStructureModule (literalSixChartScheme K))
      (e : End T₀) (_split : j ≫ p = 𝟙 _) (_mark : p ≫ j = e),
      letI : Algebra (OriginalParameters K) (End T₀) :=
        nativeActualGlobalEndBaseAlgebra (nativeActualContractionGammaHom (nativeD5SixToActualCartan K)) T₀
      ∃ p' : T₁ ⟶ nativeStructureModule (originalSixArcGlued K c),
        η.pulledUnitInclusion j ≫ p' = 𝟙 _ ∧
        p' ≫ η.pulledUnitInclusion j = H.ringIso ((1 : Base K) ⊗ₜ[OriginalParameters K] e) := by
  letI := originalWireArcDiskAlgebra c
  intro P H j p e split mark
  let R := fun a : Fin 6 => CommRingCat.of (firstArcTensor c (originalSixSurfaceWhole K (nativeD5SixChartIndex a)))
  let κ : ∀ a : Fin 6, Spec (R a) ⟶ originalSixArcGlued K c :=
    fun a => originalSixArcIncl K c (nativeD5SixChartIndex a)
  letI : ∀ a, IsOpenImmersion (κ a) := fun a => originalSixArcIncl_open K c (nativeD5SixChartIndex a)
  exact NativeActualGlobalHZeroWithRead.pulledOriginalProjection_of_pointwiseInverseCover η h
    (nativeD5FirstArcSixFiniteOuterRingSquare K c i hi) H (nativeD5OriginalSixOrderedAtlas_cover K)
    (nativeD5ArcSixOrderedAtlas K c) (funext (nativeD5ArcSixOrderedAtlas_inverse K c)) R κ
    (fun _ => rfl) point j p e split mark

#print axioms nativeD5FirstSix_pulledOriginalMark
end HigherReconstruction.D5ActualAffine
end
