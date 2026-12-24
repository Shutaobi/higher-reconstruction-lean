import HigherReconstruction.PaperJoins.Sec081ActualOldTensorSameZeroCartanAllOriginalReads
import HigherReconstruction.PaperJoins.Sec081ActualSameCentralKappaAndCartanScalarRead
import HigherReconstruction.PaperJoins.Sec081ActualFiniteCentralEndBasicFromOwnClosedCharsAndNil
import HigherReconstruction.D5GeoCompletedChartMcKay
import HigherReconstruction.PaperJoins.Sec081OriginalSixClosedCornersOnlyOldCartanMarkedMcKay

/-! The common McKay/finite-frame proof on the actual named completed End
of every chosen non-flat c-arc. Its reduction is the literal native
pointed reduction transported by the verified published/native End
equivalence. The basic input is produced from the actual physical
zero-Cartan residual characters, not postulated. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory IsLocalRing
open HigherReconstruction.D5Contact.Formal.Geometry
open HigherReconstruction.D5Contact.Formal.Geometry.Affine ChartLift
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMArcManuscriptCoordinates
open HigherReconstruction.D5Contact.Formal.Geometry.Cech Time
open HROriginalKMIndependentOldRawAtlas HROriginalSecondSixthGlue
open HROriginalKMSixArcGlued HROriginalKMSixArcToOld HROriginalKMSixCompletedToArc
open HROriginalPublishedIndependentArc HROriginalPublishedIndependentCompleted HROriginalPublishedCentralCut
open Moment Moment.Transfer Extending Moment.Transfer.GeometryMap.Reduction Summands
open scoped TensorProduct
universe u
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 350000
attribute [local instance] centralAlg local_ring noeth Disk.Ordered.scalars
variable {K : Type u} [Field K] [CharZero K] {c i : K} {hi : i^2=-1}
variable [IsLocalRing (centralRing K)]
variable {U : (independentOldRawScheme K).Modules}
variable {U₀ : (independentOldZeroCartanScheme K).Modules}
variable {T₁ : (originalSixArcGlued K c).Modules}
variable {T : (publishedIndependentCompleted K c i hi).Modules}
variable {V₀ Vt : (publishedCompletedCentralSurface K c i hi).Modules}
local notation "R" => Local.BaseRing c
local notation "S₀" => centralRing K
local notation "aC" => nativeD5PublishedCentralGamma K c i hi
local notation "α" => nativeD5PublishedCompletedGammaForTimeCut K c i hi
variable (η₁ : NativeActualRelativeSectionUnit (originalSixArcToOld K c) (nativeD5IndependentOldTransportedBundle K U) T₁)
variable (η₂ : NativeActualRelativeSectionUnit (originalSixCompletedToArc K c i hi) T₁ (nativeD5PublishedBundleAsNative K c i hi T))
variable (aff₁ : η₁.AffineLocalTensorInput) (aff₂ : η₂.AffineLocalTensorInput)
variable (point₀ : ∀ a,NativeActualTPointwiseSplit (nativeD5IndependentOldTransportedBundle K U) (nativeD5OriginalSixOrderedAtlas K a))
variable (point₁ : ∀ a,NativeActualTPointwiseSplit T₁ (nativeD5ArcSixOrderedAtlas K c a))
variable (point₂ : ∀ a,NativeActualTPointwiseSplit (nativeD5PublishedBundleAsNative K c i hi T) (nativeD5CompletedSixOrderedAtlas K c i hi a))
variable (augmented : nativeActualOriginalAugmentedRow
  (nativeD5OriginalSixLocalizedFaces K (nativeD5IndependentOldTransportedBundle K U) point₀)
  (nativeActualContractionGammaHom (nativeD5SixToActualCartan K)))
variable (P : NativeD5WholeCentralSameOriginalUnits K c i hi
  (U:=U) (U₀:=U₀) (T:=T) (V₀:=V₀) (Vt:=Vt))
variable (f₀ : ∀ a,NativeActualTPointwiseSplit V₀ (nativeD5PublishedCentralOrderedAtlas K c i hi a))
variable (ft : ∀ a,NativeActualTPointwiseSplit Vt (nativeD5PublishedCentralOrderedAtlas K c i hi a))
variable (fT : ∀ a,NativeActualTPointwiseSplit T (nativeD5PublishedCompletedOrderedAtlas K c i hi a))
variable (cut : NativeD5PublishedActualCentralMarkedTimeCut K c i hi T Vt)
variable (Kar : NativeActualOriginalKarMarkedChoice U)

include aff₁ aff₂ point₀ point₁ point₂ augmented f₀ ft fT cut in
theorem originalActualCompletedMcKayFromOwnZeroCartanCharacters81
    (hc₁ : η₁.IsCanonicalPullbackUnit) (hc₂ : η₂.IsCanonicalPullbackUnit)
    (sameUnit : P.oldToCompleted=nativeD5PublishedOldToCompletedUnitOfItsOwnTwoTensors81 K c i hi U T₁ T η₁ η₂)
    (hc : P.oldToCompleted.IsCanonicalPullbackUnit) (ht : P.completedToCentral.IsCanonicalPullbackUnit)
    (aff : ∀ s : Finset (Fin 6),s.Nonempty→P.completedToCentral.IsActualAffineBaseChange
      (nativeAtlasFiniteIntersection (nativeD5PublishedCompletedOrderedAtlas K c i hi) s))
    (readTime : NativeD5PublishedCentralCutReadsOriginal K c i hi fT P.completedToCentral aff cut)
    (finite0 : letI := nativeActualGlobalEndBaseAlgebra aC V₀; Module.Finite S₀ (End V₀))
    (finiteT : letI := nativeActualGlobalEndBaseAlgebra α T; Module.Finite R (End T))
    (χ : letI := nativeActualCentralGlobalEndKAlgebra81 c i hi V₀
      ClosedFibreVertex22→(NativeD5WholeCentralSameOriginalUnits.originalZeroCartanSheafPhysicalFibre81 K c i hi V₀)→ₐ[K]K)
    (labels : ∀ j k,χ j (P.originalZeroCartanFixedKarMarkAtKappa81 Kar f₀ k)=if k=j then 1 else 0)
    (nil : ∀ d,(∀ j,χ j d=0)→IsNilpotent d) :
    Restriction.McKay (P.originalSixKarMarkOnCompletedSheaf81 hc Kar) := by
  letI := nativeD5IndependentOldAmbientEndAlgebraForTime K U i
  letI := nativeActualOldCartanEndAlgebra U
  letI := nativeActualGlobalEndBaseAlgebra aC V₀
  letI := nativeActualGlobalEndBaseAlgebra aC Vt
  letI := nativeActualGlobalEndBaseAlgebra α T
  letI := nativeD5CompletedNativeEndAlgebra K c i hi T
  letI := nativeActualCentralGlobalEndKAlgebra81 c i hi V₀
  letI := finite0
  letI := finiteT
  let H := Kar.actualOrdinaryDiagram
  let E (j : ClosedFibreVertex22) := P.actualCentralOrigZeroEndHom f₀ (H.E j)
  let old (j : ClosedFibreVertex22) := (1:S₀)⊗ₜ[Ambient K]H.E j
  let eZero := nativeActualOldTensorToSameZeroCartanCompletedEnd81
    η₁ η₂ aff₁ aff₂ point₀ point₁ point₂ augmented P f₀ ft cut
  have er (j : ClosedFibreVertex22) : eZero (old j)=E j :=
    nativeActualOldTensorToSameZeroCartanCompletedEnd_reads81
      η₁ η₂ aff₁ aff₂ point₀ point₁ point₂ augmented P f₀ ft cut hc₁ hc₂ sameUnit hc ht fT aff readTime (H.E j)
  have ide (j : ClosedFibreVertex22) : E j*E j=E j := by
    rw [←er,←map_mul,Algebra.TensorProduct.tmul_mul_tmul,one_mul,H.ortho,if_pos rfl]
  have rlab (j k : ClosedFibreVertex22) : χ j
      (Ideal.Quotient.mk (originalAlgebraClosedScalarIdeal81 S₀ (End V₀)) (E k)) =
      if k=j then 1 else 0 := labels j k
  have bas : Basic E := originalFiniteCentralBasicFromOwnClosedCharacters81 E ide χ rlab nil
  have bOld : Basic old := originalBasicFramePullsBackAlongActualEquiv81 eZero.toRingEquiv old (by
    rw [show eZero.toRingEquiv ∘ old=E from funext er]
    exact bas)
  let ins := nativeD5IndependentOldChosenBundleCompletedEndHom K c i hi U T₁ (nativeD5PublishedBundleAsNative K c i hi T) η₁ η₂ aff₁ aff₂
    point₁ point₂ point₀ augmented
  let pointed := nativeD5IndependentOldChosenBundleCompletedPointed K c i hi U T₁ (nativeD5PublishedBundleAsNative K c i hi T) η₁ η₂ aff₁ aff₂
    point₁ point₂ point₀ augmented
  let ψ := nativeD5PublishedEndAsNativeAlgEquiv K c i hi T
  let r := pointed.reduction.red.comp ψ.toRingEquiv.toRingHom
  let v := P.originalSixKarMarkOnCompletedSheaf81 hc Kar
  have hCanon := (show (nativeD5PublishedOldToCompletedUnitOfItsOwnTwoTensors81 K c i hi U T₁ T η₁ η₂).IsCanonicalPullbackUnit from sameUnit ▸ hc)
  have phys (j : ClosedFibreVertex22) : ψ (v j)=ins (H.E j) := by
    have step := nativeD5PublishedOldPointedEndEqualsItsOwnCompositeCanonicalMap81 K c i hi U T₁ T η₁ η₂
      aff₁ aff₂ point₀ point₁ point₂ augmented hc₁ hc₂ hCanon (H.E j)
    have mapSame := nativeEqualUnitCanonicalEndMaps81 sameUnit hc hCanon (H.E j)
    have eq : ψ.symm (ins (H.E j))=v j := step.trans mapSame.symm
    exact (congrArg ψ eq).symm.trans (ψ.apply_symm_apply _)
  have read (j : ClosedFibreVertex22) : r (v j)=old j := by
    change pointed.reduction.red (ψ (v j))=old j
    rw [phys]
    exact pointed.original _
  have ker (x : End T) : r x=0 ↔ ∃ y : End T,Local.time c • y=x := by
    change pointed.reduction.red (ψ x)=0 ↔ _
    constructor
    · intro h
      obtain ⟨z,hz⟩ := (pointed.reduction.kernel _).mp h
      refine ⟨ψ.symm z,?_⟩
      apply ψ.injective
      calc
        ψ (Local.time c • ψ.symm z) = Local.time c • ψ (ψ.symm z) := ψ.toLinearEquiv.map_smul _ _
        _ = ψ x := by
          rw [ψ.apply_symm_apply]
          exact hz
    · rintro ⟨z,hz⟩
      apply (pointed.reduction.kernel _).mpr
      exact ⟨ψ z,(ψ.toLinearEquiv.map_smul (Local.time c) z).symm.trans (congrArg ψ hz)⟩
  have ht0 : Local.time c∈maximalIdeal R := Local.in_maximal c _ List.mem_cons_self
  exact ⟨(fun j => (P.originalSixKarMarkOnCompletedSheaf_idem81 hc Kar j).eq),
    finite_frame («R»:=R) (A:=End T) (D:=S₀⊗[Ambient K]End U) ht0 r ker v old bOld (funext read)⟩

#print axioms originalActualCompletedMcKayFromOwnZeroCartanCharacters81
end HigherReconstruction.D5ActualAffine
end
