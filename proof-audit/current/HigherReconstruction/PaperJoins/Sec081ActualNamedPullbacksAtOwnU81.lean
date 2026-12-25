import HigherReconstruction.PaperJoins.Sec081NamedActualPullbackExistenceAndAffineRead81

/-! Construct all original pullback bundles from the one chosen old U.
The common old zero-Cartan choice is made once outside the c,d parameters.
No old positive exactness, GD, marked End ring, or physical result occurs
in the external existence and affine-read ports. -/
set_option autoImplicit false
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing Opposite
open HigherReconstruction.D5Contact.Formal.Geometry
open HigherReconstruction.D5Contact.Formal.Geometry.Affine ChartLift
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMArcManuscriptCoordinates
open HigherReconstruction.D5Contact.Formal.Geometry.Cech Time
open HROriginalKMOriginalCartanBase
open HROriginalKMIndependentOldRawAtlas HROriginalSecondSixthGlue
open HROriginalKMSixArcGlued HROriginalKMSixArcToOld HROriginalKMSixCompletedToArc
open HROriginalPublishedIndependentArc HROriginalPublishedIndependentCompleted HROriginalPublishedCentralCut
universe u
set_option maxRecDepth 18000
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 350000

variable (K : Type u) [Field K] [CharZero K]
variable (U : (independentOldRawScheme K).Modules)

structure NativeActualOldZeroPullback81 where
  U₀ : (independentOldZeroCartanScheme K).Modules
  η₀ : NativeActualRelativeSectionUnit (independentOldZeroCartanToOld K) U U₀
  hcZero : η₀.IsCanonicalPullbackUnit

def nativeActualChooseOldZero81 (H : NativeActualPullbackExistence81.{u}) :
    NativeActualOldZeroPullback81 K U := by
  let p := nativeActualChoosePullback81 H (independentOldZeroCartanToOld K) U
  exact ⟨p.target, p.η, p.canonical⟩

variable {K U}
variable (c i : K) (hi : i^2 = -1)
variable {U₀ : (independentOldZeroCartanScheme K).Modules}
variable (η₀ : NativeActualRelativeSectionUnit (independentOldZeroCartanToOld K) U U₀)

structure NativeOwnUPullbacksForCor85 where
  T₁ : (originalSixArcGlued K c).Modules
  T : (publishedIndependentCompleted K c i hi).Modules
  V₀ : (publishedCompletedCentralSurface K c i hi).Modules
  Vt : (publishedCompletedCentralSurface K c i hi).Modules
  η₁ : NativeActualRelativeSectionUnit (originalSixArcToOld K c) (nativeD5IndependentOldTransportedBundle K U) T₁
  η₂ : NativeActualRelativeSectionUnit (originalSixCompletedToArc K c i hi) T₁ (nativeD5PublishedBundleAsNative K c i hi T)
  aff₁ : η₁.AffineLocalTensorInput
  aff₂ : η₂.AffineLocalTensorInput
  Awin : NativeActualStacks01SDAffineBaseChange.{u}
  η'₀ : NativeActualRelativeSectionUnit (publishedWholeCentralToOldZero K c i hi) U₀ V₀
  η't : NativeActualRelativeSectionUnit (publishedCompletedCentralSurface_toGraph K c i hi) T Vt
  aw₀ : NativeActualStacks01I9ForChosenUnit η₀
  aw'₀ : NativeActualStacks01I9ForChosenUnit η'₀
  awt : NativeActualStacks01I9ForChosenUnit
    (nativeD5PublishedOldToCompletedUnitOfItsOwnTwoTensors81 K c i hi U T₁ T η₁ η₂)
  aw't : NativeActualStacks01I9ForChosenUnit η't
  hc₁ : η₁.IsCanonicalPullbackUnit
  hc₂ : η₂.IsCanonicalPullbackUnit
  hcZero : η₀.IsCanonicalPullbackUnit
  hcZeroTo : η'₀.IsCanonicalPullbackUnit
  hcTime : η't.IsCanonicalPullbackUnit
  Aframes : NativeActualStacks03DOPullbackFrames81.{u}
  old : NativeActualTPointwiseSplit U (⊤ : (independentOldRawScheme K).Opens)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2800000 in
set_option synthInstance.maxHeartbeats 350000 in
def nativeOwnUPullbacksFromNamed81
    (H : NativeActualPullbackExistence81.{u})
    (L : NativeActualAffinePullbackRead81.{u})
    (Awin : NativeActualStacks01SDAffineBaseChange.{u})
    (Aframes : NativeActualStacks03DOPullbackFrames81.{u})
    (old : NativeActualTPointwiseSplit U (⊤ : (independentOldRawScheme K).Opens))
    (hcZero : η₀.IsCanonicalPullbackUnit) :
    NativeOwnUPullbacksForCor85 c i hi η₀ := by
  let e₀ := nativeToIndependentOldRawIso K
  let e := nativeToPublishedIndependentCompleted K c i hi
  let p₁ := nativeActualChoosePullback81 H (originalSixArcToOld K c)
    (nativeD5IndependentOldTransportedBundle K U)
  let p₂ := nativeActualChoosePullback81 H
    (e.inv ≫ originalSixCompletedToArc K c i hi) p₁.target
  let η₂ : NativeActualRelativeSectionUnit (originalSixCompletedToArc K c i hi)
      p₁.target (nativeD5PublishedBundleAsNative K c i hi p₂.target) :=
    NativeActualChosenPullback81.toNativeViaIso e (originalSixCompletedToArc K c i hi) p₂
  have hc₂ : η₂.IsCanonicalPullbackUnit :=
    NativeActualChosenPullback81.toNativeViaIso_isCanonical e (originalSixCompletedToArc K c i hi) p₂
  let p₀ := nativeActualChoosePullback81 H (publishedWholeCentralToOldZero K c i hi) U₀
  let pt := nativeActualChoosePullback81 H (publishedCompletedCentralSurface_toGraph K c i hi) p₂.target
  have hOld : NativeActualTPointwiseSplit (nativeD5IndependentOldTransportedBundle K U)
      (⊤ : (literalSixChartScheme K).Opens) :=
    nativeActualPointwiseFrames_of_canonicalPullback81 Aframes
      (nativeActualBundleTransportIsoUnit e₀ U)
      (nativeActualBundleTransportIsoUnit_isCanonical81 e₀ U) old
  have h₁ : NativeActualTPointwiseSplit p₁.target (⊤ : (originalSixArcGlued K c).Opens) :=
    nativeActualPointwiseFrames_of_canonicalPullback81 Aframes p₁.η p₁.canonical hOld
  have hT : NativeActualTPointwiseSplit p₂.target
      (⊤ : (publishedIndependentCompleted K c i hi).Opens) :=
    nativeActualPointwiseFrames_of_canonicalPullback81 Aframes p₂.η p₂.canonical h₁
  have h₀ : NativeActualTPointwiseSplit U₀ (⊤ : (independentOldZeroCartanScheme K).Opens) :=
    nativeActualPointwiseFrames_of_canonicalPullback81 Aframes η₀ hcZero old
  let ηt := nativeD5PublishedOldToCompletedUnitOfItsOwnTwoTensors81 K c i hi U
    p₁.target p₂.target p₁.η η₂
  have hct : ηt.IsCanonicalPullbackUnit :=
    nativeD5PublishedOldToCompletedUnitOfItsOwnTwoTensors_isCanonical81
      K c i hi U p₁.target p₂.target p₁.η η₂
      (nativeActualBundleTransportIsoUnit_isCanonical81 e₀ U) p₁.canonical hc₂
      (nativeActualModuleDirectImageSectionUnit_iso_isCanonical81 e p₂.target)
  have a₁ : p₁.η.AffineLocalTensorInput := L _ _ _ _ _ p₁.η p₁.canonical hOld
  have a₂ : η₂.AffineLocalTensorInput := L _ _ _ _ _ η₂ hc₂ h₁
  exact {
    T₁ := p₁.target
    T := p₂.target
    V₀ := p₀.target
    Vt := pt.target
    η₁ := p₁.η
    η₂ := η₂
    aff₁ := a₁
    aff₂ := a₂
    Awin := Awin
    η'₀ := p₀.η
    η't := pt.η
    aw₀ := nativeActualStacks01I9OfAffineRead81 η₀ (L _ _ _ _ _ η₀ hcZero old)
    aw'₀ := nativeActualStacks01I9OfAffineRead81 p₀.η (L _ _ _ _ _ p₀.η p₀.canonical h₀)
    awt := nativeActualStacks01I9OfAffineRead81 ηt (L _ _ _ _ _ ηt hct old)
    aw't := nativeActualStacks01I9OfAffineRead81 pt.η (L _ _ _ _ _ pt.η pt.canonical hT)
    hc₁ := p₁.canonical
    hc₂ := hc₂
    hcZero := hcZero
    hcZeroTo := p₀.canonical
    hcTime := pt.canonical
    Aframes := Aframes
    old := old }

#print axioms nativeActualChooseOldZero81
#print axioms nativeOwnUPullbacksFromNamed81
end HigherReconstruction.D5ActualAffine
end
