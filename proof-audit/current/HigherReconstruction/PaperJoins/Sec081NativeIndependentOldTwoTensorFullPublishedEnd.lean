import HigherReconstruction.PaperJoins.Sec081ActualNativeOldTwoTensorEndExactCanonicalPull
import D5ActualPublishedEndAsNativeAlgEquiv
import HigherReconstruction.PaperJoins.Sec081NativeActualTensorRightAndPullScalar
import HigherReconstruction.FVCoin

/-! The literal old two-tensor completed End of the original chosen
bundle, using the actual first and second pullback maps and the two
fixed scheme transports.  Every pure old tensor reads the same
canonical endomorphism, and the first disk action is the actual one. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry
open HigherReconstruction.D5Contact.Formal.Geometry.Affine
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMArcManuscriptCoordinates
open HigherReconstruction.D5Contact.Formal.GenericDoubleRoot HigherReconstruction.D5Contact.Formal.Singular
open HROriginalKMIndependentOldRawAtlas HROriginalSecondSixthGlue HROriginalFirstWire HROriginalKMNamedSixFaithfulTarget
open HROriginalKMSixArcGlued HROriginalKMSixArcToOld HROriginalKMSixArcContraction
open HROriginalKMSixCompletedGlued HROriginalKMSixCompletedToArc HROriginalKMSixCompletedContraction
open HROriginalKMOriginalCartanBase HROriginalKMArcGammaTarget
open HROriginalKMOriginalArcChartCompletedRings HROriginalKMActualOriginalCompletionFlat
open HROriginalPublishedIndependentCompleted Moment.Transfer
open scoped TensorProduct
universe u
set_option autoImplicit false
set_option maxRecDepth 11000
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 180000
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i^2=-1)
variable (U : (independentOldRawScheme K).Modules)
variable (T₁ : (originalSixArcGlued K c).Modules)
variable (T : (publishedIndependentCompleted K c i hi).Modules)
variable (η₁ : NativeActualRelativeSectionUnit (originalSixArcToOld K c) (nativeD5IndependentOldTransportedBundle K U) T₁)
variable (η₂ : NativeActualRelativeSectionUnit (originalSixCompletedToArc K c i hi) T₁ (nativeD5PublishedBundleAsNative K c i hi T))
variable (aff₁ : η₁.AffineLocalTensorInput) (aff₂ : η₂.AffineLocalTensorInput)
variable (point₀ : ∀ a, NativeActualTPointwiseSplit (nativeD5IndependentOldTransportedBundle K U) (nativeD5OriginalSixOrderedAtlas K a))
variable (point₁ : ∀ a, NativeActualTPointwiseSplit T₁ (nativeD5ArcSixOrderedAtlas K c a))
variable (point₂ : ∀ a, NativeActualTPointwiseSplit (nativeD5PublishedBundleAsNative K c i hi T) (nativeD5CompletedSixOrderedAtlas K c i hi a))
variable (augmented : nativeActualOriginalAugmentedRow
  (nativeD5OriginalSixLocalizedFaces K (nativeD5IndependentOldTransportedBundle K U) point₀)
  (nativeActualContractionGammaHom (nativeD5SixToActualCartan K)))
local notation "HB" => nativeD5OriginalSixTwoStageGlobalHZero K c i hi (nativeD5IndependentOldTransportedBundle K U) T₁ (nativeD5PublishedBundleAsNative K c i hi T) η₁ η₂ aff₁ aff₂
  point₀ point₁ point₂ augmented (actualOriginalSurfaceCompletionFlat c)

def nativeD5OriginalIndependentFirstArcDiskEnd81 :
    letI := originalWireArcDiskAlgebra c
    letI : Algebra (Cartan K) (End U) := nativeActualGlobalEndBaseAlgebra (originalWireGammaCartan (independentOldRawWireProjection K)) U
    letI : Algebra (Base K) (End T₁) := nativeActualGlobalEndBaseAlgebra (originalArcGammaDisk c (originalSixArcContraction K c i hi)) T₁
    (Base K⊗[Cartan K]End U)≃ₐ[Base K]End T₁ := by
  letI := originalWireArcDiskAlgebra c
  letI : Algebra (Cartan K) (End U) := nativeActualGlobalEndBaseAlgebra (originalWireGammaCartan (independentOldRawWireProjection K)) U
  letI : Algebra (Cartan K) (End (nativeD5IndependentOldTransportedBundle K U)) := nativeActualGlobalEndBaseAlgebra
    (originalWireGammaCartan (literalSixChartToFirst K ≫ toOriginalHypersurface K)) (nativeD5IndependentOldTransportedBundle K U)
  letI : Algebra (Base K) (End T₁) := nativeActualGlobalEndBaseAlgebra (originalArcGammaDisk c (originalSixArcContraction K c i hi)) T₁
  let f₀ : End U≃ₐ[Cartan K]End (nativeD5IndependentOldTransportedBundle K U) :=
    { nativeActualTransportEndEquiv (nativeToIndependentOldRawIso K) U with
      commutes' := fun b => by
        change nativeActualTransportEndEquiv (nativeToIndependentOldRawIso K) U
          (nativeActualGlobalEnd_scalarRingHom U
            (nativeActualContractionGammaHom (independentOldRawWireProjection K) (originalBToSurface K b))) =
          nativeActualGlobalEnd_scalarRingHom (nativeD5IndependentOldTransportedBundle K U)
            (nativeActualContractionGammaHom (originalSixWireProjection K) (originalBToSurface K b))
        exact nativeD5OriginalRawChosenWireEndEquiv_reads
          (independentOldRawClosureCandidate K) (independentOldRawDense K)
          (independentOldRawDense_same_ambient K) (independentOldRawCandidateDense_faithful K)
          (independentOldRawWireProjection K) (independentOldRawWireProjection_over_polynomial K) U
          (originalBToSurface K b) }
  exact (nativeActualTensorRightAlgEquiv81 (A:=Base K) f₀).trans
    (nativeD5FirstArcHZeroOverWireReads K c i hi point₁ HB.1).ringIso

def nativeD5OriginalIndependentFirstArcSurfaceAlgebra81 :
    letI := originalWireArcDiskAlgebra c
    letI : Algebra (Cartan K) (End U) := nativeActualGlobalEndBaseAlgebra (originalWireGammaCartan (independentOldRawWireProjection K)) U
    Algebra (Surface c) (Base K⊗[Cartan K]End U) := by
  letI := originalWireArcDiskAlgebra c
  letI : Algebra (Cartan K) (End U) := nativeActualGlobalEndBaseAlgebra (originalWireGammaCartan (independentOldRawWireProjection K)) U
  letI : Algebra (Surface c) (End T₁) := nativeActualGlobalEndBaseAlgebra (nativeActualContractionGammaHom (originalSixArcContraction K c i hi)) T₁
  letI : Algebra (Base K) (End T₁) := nativeActualGlobalEndBaseAlgebra (originalArcGammaDisk c (originalSixArcContraction K c i hi)) T₁
  exact nativeActualPullScalarAlongEndEquiv81 (S:=Surface c)
    (nativeD5OriginalIndependentFirstArcDiskEnd81 K c i hi U T₁ T η₁ η₂ aff₁ aff₂ point₀ point₁ point₂ augmented).toRingEquiv

theorem nativeD5OriginalIndependentFirstArcDiskAction81 :
    letI := originalWireArcDiskAlgebra c
    letI : Algebra (Cartan K) (End U) := nativeActualGlobalEndBaseAlgebra (originalWireGammaCartan (independentOldRawWireProjection K)) U
    letI := nativeD5OriginalIndependentFirstArcSurfaceAlgebra81 K c i hi U T₁ T η₁ η₂ aff₁ aff₂ point₀ point₁ point₂ augmented
    DiskAction c (Base K⊗[Cartan K]End U) := by
  letI := originalWireArcDiskAlgebra c
  letI : Algebra (Cartan K) (End U) := nativeActualGlobalEndBaseAlgebra (originalWireGammaCartan (independentOldRawWireProjection K)) U
  letI : Algebra (Surface c) (End T₁) := nativeActualGlobalEndBaseAlgebra (nativeActualContractionGammaHom (originalSixArcContraction K c i hi)) T₁
  letI : Algebra (Base K) (End T₁) := nativeActualGlobalEndBaseAlgebra (originalArcGammaDisk c (originalSixArcContraction K c i hi)) T₁
  let F := nativeD5OriginalIndependentFirstArcDiskEnd81 K c i hi U T₁ T η₁ η₂ aff₁ aff₂ point₀ point₁ point₂ augmented
  letI := nativeD5OriginalIndependentFirstArcSurfaceAlgebra81 K c i hi U T₁ T η₁ η₂ aff₁ aff₂ point₀ point₁ point₂ augmented
  intro x
  apply F.injective
  change F (F.symm (algebraMap (Surface c) (End T₁) (Ideal.Quotient.mk (Affine.equation c) (MvPolynomial.C x)))) =
    F (algebraMap (Base K) (Base K⊗[Cartan K]End U) x)
  rw [F.apply_symm_apply,F.commutes]
  rfl

def nativeD5OriginalIndependentOldTwoTensorPublishedEnd81 :
    letI := originalWireArcDiskAlgebra c
    letI := completedOriginalTargetAlgebra c
    letI : Algebra (Cartan K) (End U) := nativeActualGlobalEndBaseAlgebra (originalWireGammaCartan (independentOldRawWireProjection K)) U
    letI := nativeD5OriginalIndependentFirstArcSurfaceAlgebra81 K c i hi U T₁ T η₁ η₂ aff₁ aff₂ point₀ point₁ point₂ augmented
    letI : Algebra (Local.BaseRing c) (End T) := nativeActualGlobalEndBaseAlgebra (nativeActualContractionGammaHom (publishedIndependentCompletedContraction K c i hi)) T
    (Local.BaseRing c⊗[Surface c](Base K⊗[Cartan K]End U))≃ₐ[Local.BaseRing c]End T := by
  letI := originalWireArcDiskAlgebra c
  letI := completedOriginalTargetAlgebra c
  letI : Algebra (Cartan K) (End U) := nativeActualGlobalEndBaseAlgebra (originalWireGammaCartan (independentOldRawWireProjection K)) U
  letI : Algebra (Surface c) (End T₁) := nativeActualGlobalEndBaseAlgebra (nativeActualContractionGammaHom (originalSixArcContraction K c i hi)) T₁
  letI : Algebra (Local.BaseRing c) (End (nativeD5PublishedBundleAsNative K c i hi T)) := nativeD5CompletedNativeEndAlgebra K c i hi T
  letI : Algebra (Local.BaseRing c) (End T) := nativeActualGlobalEndBaseAlgebra (nativeActualContractionGammaHom (publishedIndependentCompletedContraction K c i hi)) T
  letI : Algebra (Base K) (End T₁) := nativeActualGlobalEndBaseAlgebra (originalArcGammaDisk c (originalSixArcContraction K c i hi)) T₁
  let F := nativeD5OriginalIndependentFirstArcDiskEnd81 K c i hi U T₁ T η₁ η₂ aff₁ aff₂ point₀ point₁ point₂ augmented
  letI := nativeD5OriginalIndependentFirstArcSurfaceAlgebra81 K c i hi U T₁ T η₁ η₂ aff₁ aff₂ point₀ point₁ point₂ augmented
  let G := nativeActualScalarPullEndAlgEquiv81 (S:=Surface c) F.toRingEquiv
  exact ((nativeActualTensorRightAlgEquiv81 (A:=Local.BaseRing c) G).trans HB.2.ringIso).trans
    (nativeD5PublishedEndAsNativeAlgEquiv K c i hi T).symm

theorem nativeD5OriginalIndependentOldTwoTensorPublishedEnd_reads81 (x : End U) :
    letI := originalWireArcDiskAlgebra c
    letI := completedOriginalTargetAlgebra c
    letI : Algebra (Cartan K) (End U) := nativeActualGlobalEndBaseAlgebra (originalWireGammaCartan (independentOldRawWireProjection K)) U
    letI := nativeD5OriginalIndependentFirstArcSurfaceAlgebra81 K c i hi U T₁ T η₁ η₂ aff₁ aff₂ point₀ point₁ point₂ augmented
    letI : Algebra (Local.BaseRing c) (End T) := nativeActualGlobalEndBaseAlgebra (nativeActualContractionGammaHom (publishedIndependentCompletedContraction K c i hi)) T
    letI : Algebra (Local.BaseRing c) (End (nativeD5PublishedBundleAsNative K c i hi T)) := nativeD5CompletedNativeEndAlgebra K c i hi T
    nativeD5OriginalIndependentOldTwoTensorPublishedEnd81 K c i hi U T₁ T η₁ η₂ aff₁ aff₂ point₀ point₁ point₂ augmented
      ((1:Local.BaseRing c)⊗ₜ[Surface c]((1:Base K)⊗ₜ[Cartan K]x)) =
    (nativeD5PublishedEndAsNativeAlgEquiv K c i hi T).symm
      (nativeD5IndependentOldChosenBundleCompletedEndHom K c i hi U T₁ (nativeD5PublishedBundleAsNative K c i hi T) η₁ η₂ aff₁ aff₂ point₁ point₂ point₀ augmented x) := by
  letI := originalWireArcDiskAlgebra c
  letI := completedOriginalTargetAlgebra c
  letI : Algebra (Cartan K) (End U) := nativeActualGlobalEndBaseAlgebra (originalWireGammaCartan (independentOldRawWireProjection K)) U
  letI : Algebra (Cartan K) (End (nativeD5IndependentOldTransportedBundle K U)) := nativeActualGlobalEndBaseAlgebra
    (originalWireGammaCartan (literalSixChartToFirst K ≫ toOriginalHypersurface K)) (nativeD5IndependentOldTransportedBundle K U)
  letI : Algebra (Surface c) (End T₁) := nativeActualGlobalEndBaseAlgebra (nativeActualContractionGammaHom (originalSixArcContraction K c i hi)) T₁
  letI : Algebra (Base K) (End T₁) := nativeActualGlobalEndBaseAlgebra (originalArcGammaDisk c (originalSixArcContraction K c i hi)) T₁
  letI : Algebra (Local.BaseRing c) (End (nativeD5PublishedBundleAsNative K c i hi T)) := nativeD5CompletedNativeEndAlgebra K c i hi T
  letI : Algebra (Local.BaseRing c) (End T) := nativeActualGlobalEndBaseAlgebra (nativeActualContractionGammaHom (publishedIndependentCompletedContraction K c i hi)) T
  let F := nativeD5OriginalIndependentFirstArcDiskEnd81 K c i hi U T₁ T η₁ η₂ aff₁ aff₂ point₀ point₁ point₂ augmented
  letI := nativeD5OriginalIndependentFirstArcSurfaceAlgebra81 K c i hi U T₁ T η₁ η₂ aff₁ aff₂ point₀ point₁ point₂ augmented
  let G := nativeActualScalarPullEndAlgEquiv81 (S:=Surface c) F.toRingEquiv
  let Ψ := nativeD5PublishedEndAsNativeAlgEquiv K c i hi T
  change Ψ.symm (HB.2.ringIso (nativeActualTensorRightAlgEquiv81 (A:=Local.BaseRing c) G
    ((1:Local.BaseRing c)⊗ₜ[Surface c]((1:Base K)⊗ₜ[Cartan K]x)))) = _
  rw [nativeActualTensorRightAlgEquiv_tmul81,nativeActualScalarPullEndAlgEquiv_read81]
  have first : F ((1:Base K)⊗ₜ[Cartan K]x) =
      (nativeD5FirstArcHZeroOverWireReads K c i hi point₁ HB.1).ringIso
        ((1:Base K)⊗ₜ[Cartan K]((nativeActualBundleTransportAlongIso (nativeToIndependentOldRawIso K)).map x)) := by
    unfold F nativeD5OriginalIndependentFirstArcDiskEnd81
    rw [AlgEquiv.trans_apply,nativeActualTensorRightAlgEquiv_tmul81]
    rfl
  rw [show F.toRingEquiv ((1:Base K)⊗ₜ[Cartan K]x)=F ((1:Base K)⊗ₜ[Cartan K]x) from rfl,first]
  exact congrArg Ψ.symm
    (nativeD5OriginalChosenBundleCompletedEnd_reads_two_tensors K c i hi
      (nativeToIndependentOldRawIso K) U T₁ (nativeD5PublishedBundleAsNative K c i hi T) η₁ η₂ aff₁ aff₂ point₀ point₁ point₂ augmented x).symm

#print axioms nativeD5OriginalIndependentFirstArcDiskEnd81
#print axioms nativeD5OriginalIndependentFirstArcDiskAction81
#print axioms nativeD5OriginalIndependentOldTwoTensorPublishedEnd81
#print axioms nativeD5OriginalIndependentOldTwoTensorPublishedEnd_reads81
end HigherReconstruction.D5ActualAffine
end
