import HigherReconstruction.PaperJoins.Sec081ActualPublishedCompositeSameNativeEndReads
import HigherReconstruction.PaperJoins.Sec081OriginalTimeCutReadsAllOldKarArrows
import D5ActualPublishedCentralOldTensorFromOriginalPointed

/-! The old ambient tensor onto the physical zero-Cartan completed End
reads every original operator on the same path. The sole same-unit
equation is definitional for nativeD5WholeCentralUnitsOfSameOriginalTwoTensors81,
not a supplied comparison of algebra maps. The genuine t-cut and
two central-path comparison do the remaining work. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry
open HigherReconstruction.D5Contact.Formal.Geometry.Affine
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMArcManuscriptCoordinates
open HROriginalKMIndependentOldRawAtlas HROriginalSecondSixthGlue
open HROriginalKMSixArcGlued HROriginalKMSixArcToOld HROriginalKMSixCompletedToArc
open HROriginalPublishedIndependentArc HROriginalPublishedIndependentCompleted HROriginalPublishedCentralCut
open ChartLift Moment.Transfer.GeometryMap.Reduction
open scoped TensorProduct
universe u
set_option autoImplicit false
set_option maxRecDepth 13000
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 200000
attribute [local instance] centralAlg
theorem nativeEqualUnitCanonicalEndMaps81
    {X Y : Scheme.{u}} {g : Y⟶X} {U : X.Modules} {T : Y.Modules}
    {η ξ : NativeActualRelativeSectionUnit g U T} (same : η=ξ)
    (hη : η.IsCanonicalPullbackUnit) (hξ : ξ.IsCanonicalPullbackUnit) (x : End U) :
    η.originalCanonicalEndRingHom81 hη x=ξ.originalCanonicalEndRingHom81 hξ x := by
  cases same
  rfl
variable {K : Type u} [Field K] [CharZero K] {c i : K} {hi : i^2 = -1}
variable {U : (independentOldRawScheme K).Modules} {U₀ : (independentOldZeroCartanScheme K).Modules}
variable {T₁ : (originalSixArcGlued K c).Modules}
variable {T : (publishedIndependentCompleted K c i hi).Modules}
variable {V₀ Vt : (publishedCompletedCentralSurface K c i hi).Modules}
variable (η₁ : NativeActualRelativeSectionUnit (originalSixArcToOld K c) (nativeD5IndependentOldTransportedBundle K U) T₁)
variable (η₂ : NativeActualRelativeSectionUnit (originalSixCompletedToArc K c i hi) T₁ (nativeD5PublishedBundleAsNative K c i hi T))
variable (aff₁ : η₁.AffineLocalTensorInput) (aff₂ : η₂.AffineLocalTensorInput)
variable (point₀ : ∀ a, NativeActualTPointwiseSplit (nativeD5IndependentOldTransportedBundle K U) (nativeD5OriginalSixOrderedAtlas K a))
variable (point₁ : ∀ a, NativeActualTPointwiseSplit T₁ (nativeD5ArcSixOrderedAtlas K c a))
variable (point₂ : ∀ a, NativeActualTPointwiseSplit (nativeD5PublishedBundleAsNative K c i hi T) (nativeD5CompletedSixOrderedAtlas K c i hi a))
variable (augmented : nativeActualOriginalAugmentedRow
  (nativeD5OriginalSixLocalizedFaces K (nativeD5IndependentOldTransportedBundle K U) point₀)
  (nativeActualContractionGammaHom (nativeD5SixToActualCartan K)))
variable (P : NativeD5WholeCentralSameOriginalUnits K c i hi
  (U:=U) (U₀:=U₀) (T:=T) (V₀:=V₀) (Vt:=Vt))
variable (f₀ : ∀ a,NativeActualTPointwiseSplit V₀ (nativeD5PublishedCentralOrderedAtlas K c i hi a))
variable (ft : ∀ a,NativeActualTPointwiseSplit Vt (nativeD5PublishedCentralOrderedAtlas K c i hi a))
variable (cut : NativeD5PublishedActualCentralMarkedTimeCut K c i hi T Vt)

def nativeActualOldTensorToSameZeroCartanCompletedEnd81 :
    letI := nativeD5IndependentOldAmbientEndAlgebraForTime K U i
    letI := nativeActualGlobalEndBaseAlgebra (nativeD5PublishedCentralGamma K c i hi) V₀
    centralRing K⊗[Ambient K]End U ≃ₐ[centralRing K]End V₀ := by
  letI := nativeD5IndependentOldAmbientEndAlgebraForTime K U i
  letI := nativeActualGlobalEndBaseAlgebra (nativeD5PublishedCentralGamma K c i hi) V₀
  letI := nativeActualGlobalEndBaseAlgebra (nativeD5PublishedCentralGamma K c i hi) Vt
  exact (nativeD5PublishedCentralOldTensor_from_originalPointed K c i hi U T₁ T η₁ η₂ aff₁ aff₂
    point₀ point₁ point₂ augmented cut).trans (P.actualCentralEndAlgEquiv f₀ ft).symm

theorem nativeActualOldTensorToSameZeroCartanCompletedEnd_reads81
    (hc₁ : η₁.IsCanonicalPullbackUnit) (hc₂ : η₂.IsCanonicalPullbackUnit)
    (sameUnit : P.oldToCompleted=nativeD5PublishedOldToCompletedUnitOfItsOwnTwoTensors81 K c i hi U T₁ T η₁ η₂)
    (hc : P.oldToCompleted.IsCanonicalPullbackUnit) (ht : P.completedToCentral.IsCanonicalPullbackUnit)
    (fT : ∀ a,NativeActualTPointwiseSplit T (nativeD5PublishedCompletedOrderedAtlas K c i hi a))
    (aff : ∀ s : Finset (Fin 6),s.Nonempty→P.completedToCentral.IsActualAffineBaseChange
      (nativeAtlasFiniteIntersection (nativeD5PublishedCompletedOrderedAtlas K c i hi) s))
    (read : NativeD5PublishedCentralCutReadsOriginal K c i hi fT P.completedToCentral aff cut)
    (g : End U) :
    letI := nativeD5IndependentOldAmbientEndAlgebraForTime K U i
    letI := nativeActualGlobalEndBaseAlgebra (nativeD5PublishedCentralGamma K c i hi) V₀
    nativeActualOldTensorToSameZeroCartanCompletedEnd81 η₁ η₂ aff₁ aff₂ point₀ point₁ point₂ augmented P f₀ ft cut
      ((1:centralRing K)⊗ₜ[Ambient K]g)=P.actualCentralOrigZeroEndHom f₀ g := by
  letI := nativeD5IndependentOldAmbientEndAlgebraForTime K U i
  letI := nativeActualGlobalEndBaseAlgebra (nativeD5PublishedCentralGamma K c i hi) V₀
  letI := nativeActualGlobalEndBaseAlgebra (nativeD5PublishedCentralGamma K c i hi) Vt
  letI := nativeActualGlobalEndBaseAlgebra (nativeD5PublishedCompletedGammaForTimeCut K c i hi) T
  let Z := P.actualCentralEndAlgEquiv f₀ ft
  have hc' : (nativeD5PublishedOldToCompletedUnitOfItsOwnTwoTensors81 K c i hi U T₁ T η₁ η₂).IsCanonicalPullbackUnit := sameUnit ▸ hc
  have step := nativeD5PublishedOldPointedEndEqualsItsOwnCompositeCanonicalMap81 K c i hi U T₁ T η₁ η₂ aff₁ aff₂
    point₀ point₁ point₂ augmented hc₁ hc₂ hc' g
  have endEq := nativeEqualUnitCanonicalEndMaps81 sameUnit hc hc' g
  have time := P.originalLiteralTCutReadsEveryOldArrow81 fT ft aff hc ht cut read g
  have eTime := nativeD5PublishedCentralOldTensor_from_originalPointed_reads K c i hi U T₁ T η₁ η₂ aff₁ aff₂ point₀ point₁ point₂ augmented cut g
  change Z.symm ((nativeD5PublishedCentralOldTensor_from_originalPointed K c i hi U T₁ T η₁ η₂ aff₁ aff₂
    point₀ point₁ point₂ augmented cut) ((1:centralRing K)⊗ₜ[Ambient K]g)) = _
  calc
    _ = Z.symm (P.actualCentralTimeEndHom ft g) :=
      congrArg Z.symm (eTime.trans ((congrArg cut.red (step.trans endEq.symm)).trans time))
    _ = P.actualCentralOrigZeroEndHom f₀ g :=
      (congrArg Z.symm (P.actualCentralEndAlgEquiv_reads_all_oldEnd f₀ ft g).symm).trans
        (Z.symm_apply_apply _)

#print axioms nativeActualOldTensorToSameZeroCartanCompletedEnd_reads81
end HigherReconstruction.D5ActualAffine
end
