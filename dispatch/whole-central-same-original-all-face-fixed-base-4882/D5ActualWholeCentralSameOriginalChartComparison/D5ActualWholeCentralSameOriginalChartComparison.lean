import D5ActualWholeCentralOldZeroUnits
import D5ActualRelativeAffineUnitAlongComposite
import D5ActualSameOriginalAffinePullbackUniqueness

/-! Compare the same originally selected sheaf along the genuine
old-origin and literal time-cut paths. The composite affine tensor
certificates follow from the two actual stages on each path. There is
no fresh hypothesis that the two central sheaves or their tensor
comparisons coincide. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMIndependentOldRawAtlas HROriginalPublishedCentralCut
open HROriginalPublishedIndependentCompleted HROriginalPublishedIndependentArc
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)
variable {U : (independentOldRawScheme K).Modules}
variable {U₀ : (independentOldZeroCartanScheme K).Modules}
variable {T : (publishedIndependentCompleted K c i hi).Modules}
variable {V₀ Vt : (publishedCompletedCentralSurface K c i hi).Modules}
variable (W : (independentOldRawScheme K).Opens)

theorem nativeD5WholeCentralOriginalZero_affine
    (η₀ : NativeActualRelativeSectionUnit (independentOldZeroCartanToOld K) U U₀)
    (η' : NativeActualRelativeSectionUnit (publishedWholeCentralToOldZero K c i hi) U₀ V₀)
    (h₀ : η₀.IsActualAffineBaseChange W)
    (h' : η'.IsActualAffineBaseChange ((independentOldZeroCartanToOld K) ⁻¹ᵁ W)) :
    (nativeD5WholeCentralUnitViaOriginalZero K c i hi η₀ η').IsActualAffineBaseChange W :=
  NativeActualRelativeSectionUnit.transport_isActualAffineBaseChange
    (publishedWholeCentralToOldZero_reads_old K c i hi) (η₀.alongComposite η') W
    (η₀.alongComposite_isActualAffineBaseChange η' W h₀ h')

theorem nativeD5WholeCentralLiteralTime_affine
    (ηt : NativeActualRelativeSectionUnit
      (publishedIndependentCompletedToArc K c i hi ≫ publishedIndependentArcToOld K c i hi) U T)
    (η' : NativeActualRelativeSectionUnit (publishedCompletedCentralSurface_toGraph K c i hi) T Vt)
    (ht : ηt.IsActualAffineBaseChange W)
    (h' : η'.IsActualAffineBaseChange
      ((publishedIndependentCompletedToArc K c i hi ≫ publishedIndependentArcToOld K c i hi) ⁻¹ᵁ W)) :
    (nativeD5WholeCentralUnitViaLiteralTime K c i hi ηt η').IsActualAffineBaseChange W :=
  ηt.alongComposite_isActualAffineBaseChange η' W ht h'

def nativeD5WholeCentralSameOriginalChartIso
    (η₀ : NativeActualRelativeSectionUnit (independentOldZeroCartanToOld K) U U₀)
    (η'₀ : NativeActualRelativeSectionUnit (publishedWholeCentralToOldZero K c i hi) U₀ V₀)
    (ηt : NativeActualRelativeSectionUnit
      (publishedIndependentCompletedToArc K c i hi ≫ publishedIndependentArcToOld K c i hi) U T)
    (η't : NativeActualRelativeSectionUnit (publishedCompletedCentralSurface_toGraph K c i hi) T Vt)
    (h₀ : η₀.IsActualAffineBaseChange W)
    (h'₀ : η'₀.IsActualAffineBaseChange ((independentOldZeroCartanToOld K) ⁻¹ᵁ W))
    (ht : ηt.IsActualAffineBaseChange W)
    (h't : η't.IsActualAffineBaseChange
      ((publishedIndependentCompletedToArc K c i hi ≫ publishedIndependentArcToOld K c i hi) ⁻¹ᵁ W)) :
    chartSections ((publishedWholeCentralToOld K c i hi) ⁻¹ᵁ W) V₀ ≃ₗ[
      nativeActualPullbackRing (publishedWholeCentralToOld K c i hi) W]
      chartSections ((publishedWholeCentralToOld K c i hi) ⁻¹ᵁ W) Vt :=
  actualSameOriginalAffinePullbackIso W
    (nativeD5WholeCentralUnitViaOriginalZero K c i hi η₀ η'₀)
    (nativeD5WholeCentralUnitViaLiteralTime K c i hi ηt η't)
    (nativeD5WholeCentralOriginalZero_affine K c i hi W η₀ η'₀ h₀ h'₀)
    (nativeD5WholeCentralLiteralTime_affine K c i hi W ηt η't ht h't)

#print axioms nativeD5WholeCentralOriginalZero_affine
#print axioms nativeD5WholeCentralLiteralTime_affine
#print axioms nativeD5WholeCentralSameOriginalChartIso
end HigherReconstruction.D5ActualAffine
end
